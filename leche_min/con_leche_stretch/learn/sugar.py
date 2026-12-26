"""Chapter 5. `LET` and `MATCH` are abbreviations of forms earlier chapters check.

Run:
    python3 -m learn.sugar examples/05/let_id.txt --trace
    python3 -m learn.sugar examples/05/match_add.txt --trace
    python3 -m learn.sugar --self-test

`LET x : Ty := value IN body` is the application

    (FUN (x : Ty) => body) value

The colon after `x` types that binder. The `:=` starts the value. The
word `IN` starts the body. The parser builds the application directly.
There is no `LET` record for the checker to handle. In the trace of
`let_id`, the body contains `(FUN (q : Pa) => q) p`. That application has
type `Pa`, because chapter 1 substitutes the argument `p` into the result
type of the function. The trace line that says beta appears when a type
comparison has to compute a term. In this chapter that line is in
`examples/05/match_add.txt`, where `add n zero` computes to `n`.

`MATCH` is a `REC` with the method functions built for you. You write the
constructor name and one name per input of that constructor's method:

    MATCH m
      MOTIVE: FUN (k : Nat) => Nat
    | zero => n
    | succ k ih => succ ih
    END

The colon after the word `MOTIVE` starts the motive term. The motive is
the same kind of function as on a `REC`: a function of the value, naming
the type you are building. `zero` has no inputs, so that branch writes
no names between `zero` and `=>`. `succ` has two inputs. `k` is the
smaller number. `ih` is the result already computed for `k`. This file
asks `method_type`, from chapter 4, for the type of each input. It wraps
the term after `=>` in one `FUN` per input, using the names you wrote.
It checks that the number of names equals the number of inputs. It then
hands the resulting `REC` to `rule_rec` from chapter 4, which checks
that each method body has the computed type. This file does not contain
a second copy of those rules.
"""

from __future__ import annotations

import sys

from learn.core import (
    App,
    Hooks,
    Lam,
    Match,
    Method,
    Pi,
    Rec,
    chapter_main,
    ctx_names,
    expect_fail,
    expect_ok,
    infer,
    push,
    require_role,
    show,
    sort_role,
    whnf,
    bind,
)
from learn.inductive import make_env, method_type, parse_inductive, split_target
from learn.nat import parse_rec
from learn.terms import Arm, Const, spine


USAGE = "usage: python3 -m learn.sugar FILE [--trace]\n       python3 -m learn.sugar --self-test\n"


def make_hooks() -> Hooks:
    hooks = Hooks()
    hooks.term_forms["REC"] = parse_rec
    hooks.term_forms["LET"] = parse_let
    hooks.term_forms["MATCH"] = parse_match
    hooks.decl_forms["INDUCTIVE"] = parse_inductive
    from learn.inductive import add_inductive, rule_rec, step_rec

    hooks.rule_rec = rule_rec
    hooks.step_rec = step_rec
    hooks.add_inductive = add_inductive
    hooks.elaborate = elaborate
    return hooks


def parse_let(p):
    """Parse `LET x : Ty := value IN body` into `(FUN (x : Ty) => body) value`.

    There is no record for `LET`. The checker sees an ordinary application.
    In `let_id` the trace shows that application. Beta runs later, when
    `whnf` has to compute a term during a type comparison, as it does for
    `add n zero` in `match_add`.
    """
    from learn.core import parse_term

    line = p.cur().line
    p.take_name("LET")
    if p.at_name("_"):
        name = p.take_name("_")
    else:
        name = p.take_ident()
    p.take_sym(":")
    ty = parse_term(p)
    p.take_sym(":=")
    value = parse_term(p)
    p.take_name("IN")
    body = parse_term(p)
    return App(Lam(name, ty, body, line), value, line)


def parse_match(p):
    from learn.core import parse_term

    line = p.cur().line
    p.take_name("MATCH")
    target = parse_term(p)
    p.take_name("MOTIVE")
    p.take_sym(":")
    motive = parse_term(p)
    arms = []
    while p.at_sym("|"):
        aline = p.cur().line
        p.take_sym("|")
        ctor = p.take_ident()
        names = []
        while p.at_name():
            names.append(p.take_ident())
        p.take_sym("=>")
        body = parse_term(p)
        arms.append(Arm(ctor, names, body, aline))
    p.take_name("END")
    return Match(target, motive, arms, line)


def elaborate(term, ctx, st):
    """Walk `term` and replace each `MATCH` with the `REC` from `expand_match`.

    A `MATCH` inside a `FUN`, a `FORALL`, an application, or another `REC`
    is replaced too. For a `FUN`, the domain is bound only so a `MATCH`
    in the body can see that binder. The `FUN` returned here still carries
    the domain text from the file. The later `bind` of the whole definition
    turns the names in that domain into numbers.
    """
    if isinstance(term, Match):
        return expand_match(term, ctx, st)
    if isinstance(term, Lam):
        dom = elaborate(term.dom, ctx, st)
        dom_b = bind(dom, ctx_names(ctx), st)
        body = elaborate(term.body, push(ctx, term.name, dom_b), st)
        return Lam(term.name, dom, body, term.line)
    if isinstance(term, Pi):
        dom = elaborate(term.dom, ctx, st)
        dom_b = bind(dom, ctx_names(ctx), st)
        cod = elaborate(term.cod, push(ctx, term.name, dom_b), st)
        return Pi(term.name, dom, cod, term.line)
    if isinstance(term, App):
        return App(elaborate(term.fn, ctx, st), elaborate(term.arg, ctx, st), term.line)
    if isinstance(term, Rec):
        methods = []
        for method in term.methods:
            methods.append(Method(method.ctor, elaborate(method.body, ctx, st), method.line))
        return Rec(term.ind, elaborate(term.motive, ctx, st), methods, elaborate(term.target, ctx, st), term.line)
    return term


def expand_match(match, ctx, st):
    """Build the `REC` for one `MATCH`.

    `method_type` supplies the type of each constructor's method. Each
    input of that type becomes one `FUN` around the branch. For
    `| succ k ih => succ ih`, the `succ` method has two inputs, and the
    names in order are `k` and `ih`. The branch becomes
    `FUN (k : Nat) => FUN (ih : motive k) => succ ih`. The types on `k`
    and `ih` come from `method_type`. The `match` does not write those
    types. If the number of names differs from the number of inputs, this
    function fails. `rule_rec` in chapter 4 then checks the `rec` that
    this function returns.
    """
    st.trace.note("MATCH asks the checker for the method types, then builds a REC")
    names = ctx_names(ctx)
    motive = bind(elaborate(match.motive, ctx, st), names, st)
    target = bind(elaborate(match.target, ctx, st), names, st)
    motive, _motive_ty = infer(motive, ctx, st)
    target, target_ty = infer(target, ctx, st)
    head, _args = spine(whnf(target_ty, st))
    if not isinstance(head, Const) or head.text not in st.env.inds:
        st.fail(match.line, "MATCH target must be an inductive value. Found `" + show(target_ty, names) + "`.")
    ind = st.env.inds[head.text]
    param_vals, _indexes = split_target(ind, target_ty, match.line, ctx, st)
    if len(match.arms) != len(ind.ctors):
        st.fail(match.line, "`" + ind.name + "` has " + str(len(ind.ctors)) + " constructor(s).")
    methods = []
    for ctor, arm in zip(ind.ctors, match.arms):
        if arm.ctor != ctor.name:
            st.fail(arm.line, "expected `| " + ctor.name + "`, found `| " + arm.ctor + "`. Keep constructor order.")
        expected = method_type(ind, ctor, param_vals, motive, st, arm.line)
        doms = peel_pis(expected, st)
        if len(doms) != len(arm.names):
            st.fail(
                arm.line,
                "`" + ctor.name + "` has " + str(len(doms)) + " method input(s), and you wrote "
                + str(len(arm.names)) + " name(s).",
            )
        local = ctx
        for name, dom in zip(arm.names, doms):
            require_role(st, name, sort_role(dom, st), arm.line, show(dom, ctx_names(local)))
            local = push(local, name, dom)
        body = bind(elaborate(arm.body, local, st), ctx_names(local), st)
        lam = body
        pairs = []
        for name, dom in zip(arm.names, doms):
            pairs.append((name, dom))
        for name, dom in reversed(pairs):
            lam = Lam(name, dom, lam, arm.line)
        methods.append(Method(ctor.name, lam, arm.line))
    return Rec(ind.name, motive, methods, target, match.line)


def peel_pis(ty, st) -> list:
    doms = []
    while isinstance(whnf(ty, st), Pi):
        ty = whnf(ty, st)
        doms.append(ty.dom)
        ty = ty.cod
    return doms


def self_test() -> None:
    hooks = make_hooks()
    expect_ok("examples/05/let_id.txt", make_env, hooks, "proved let_id")
    expect_ok("examples/05/match_add.txt", make_env, hooks, "proved add_zero_right")
    expect_fail("examples/05/fail_pattern.txt", make_env, hooks, "method input")
    expect_ok("examples/05/bool_not.txt", make_env, hooks, "proved notb_notb")
    expect_ok("examples/05/bool_and.txt", make_env, hooks, "proved andb_idem")
    expect_ok("examples/05/bool_or.txt", make_env, hooks, "proved orb_notb")
    expect_ok("examples/05/bool_and_comm.txt", make_env, hooks, "proved andb_comm")
    expect_ok("examples/05/bool_demorgan.txt", make_env, hooks, "proved demorgan_and")
    print("chapter 5: self-test ok")


def main(argv: list[str]) -> int:
    if len(argv) >= 2 and argv[1] == "--self-test":
        self_test()
        return 0
    return chapter_main(argv, make_env, make_hooks(), USAGE)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
