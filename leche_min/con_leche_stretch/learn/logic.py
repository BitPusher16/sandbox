"""Chapter 3. `Empty` and `And`, with the method types written out.

Run:
    python3 -m learn.logic examples/03/empty.txt
    python3 -m learn.logic examples/03/and_swap.txt
    python3 -m learn.logic examples/03/fail_prop_elim.txt
    python3 -m learn.logic --self-test

Read learn/nat.py first. This file adds two propositions. Their method
types are Python formulas, as the `Nat` method types were in chapter 2.

`Empty` has type `Prop` and no constructors. There is no closed term of
type `Empty`. A `REC Empty` has no methods, because there is no
constructor to give a method to. The motive may return any sort. It may
return a `Prop`, and it may return `Type 0`, so from an assumption of
`Empty` the `REC` may build a `Nat`. No method runs on that assumption:
a target of type `Empty` is never a constructor, so iota never returns
a value built out of the proof. `Empty` is a proposition, and its type
is `Prop`, so the name has one leading capital.

`And Pa Qa` has type `Prop` and one constructor, `conj`. A `REC And` has
one method, the `conj` method. The motive must return `Prop`. The method
is allowed to look at the proofs inside `conj`. If the motive could
return `Type 0`, the method could return a `Nat`, and a proof of a
proposition would contain a number. examples/03/fail_prop_elim.txt is
that attempt: the motive returns `Nat`, and the `conj` method returns
`zero`. The checker rejects the motive. `Empty` is exempt because it
has no constructor and therefore no method that could return a number.
`And`, `Pa`, and `Qa` are propositions, so each name has one leading
capital. `conj`, `p`, and `q` are proofs, so those names are lowercase.

`and_conj_method_type` is the type of the `conj` method, written the
way `nat_succ_method_type` wrote the type of the `succ` method.
"""

from __future__ import annotations

import sys

from learn.core import (
    PROP,
    App,
    BVar,
    Const,
    Env,
    Method,
    Pi,
    Rec,
    chapter_main,
    check,
    conv,
    ctx_names,
    expect_fail,
    expect_ok,
    infer,
    push,
    show,
    whnf,
)
from learn.nat import IOTA, REC_RULES, make_hooks
from learn.terms import Sort, shift, spine, term_line


USAGE = "usage: python3 -m learn.logic FILE [--trace]\n       python3 -m learn.logic --self-test\n"


def install(env: Env) -> None:
    env.builtins["Empty"] = PROP(0)
    env.builtins["And"] = Pi("Pa", PROP(0), Pi("Qa", PROP(0), PROP(0), 0), 0)
    # FORALL (Pa : Prop), FORALL (Qa : Prop), Pa -> Qa -> And Pa Qa
    # Indexes in the innermost type: q=#0, p=#1, Qa=#2, Pa=#3.
    and_pq = App(App(Const("And", 0), BVar(3, 0), 0), BVar(2, 0), 0)
    arrow_q = Pi("_", BVar(1, 0), and_pq, 0)
    arrow_p = Pi("_", BVar(1, 0), arrow_q, 0)
    env.builtins["conj"] = Pi("Pa", PROP(0), Pi("Qa", PROP(0), arrow_p, 0), 0)


def make_env() -> Env:
    from learn.nat import make_env as nat_env

    env = nat_env()
    install(env)
    return env


def _take_pi(ty, expected_dom, ctx, st, line: int, why: str):
    ty_n = whnf(ty, st)
    if not isinstance(ty_n, Pi):
        st.fail(line, why)
    conv(ty_n.dom, expected_dom, ctx, st, line)
    return ty_n.cod, push(ctx, ty_n.name, ty_n.dom)


def rule_rec_empty(rec, ctx, st):
    if len(rec.methods) != 0:
        st.fail(rec.line, "`Empty` has no constructors, so `REC Empty` has no `METHOD` lines.")
    motive, motive_ty = infer(rec.motive, ctx, st)
    cod, _local = _take_pi(
        motive_ty,
        Const("Empty", rec.line),
        ctx,
        st,
        term_line(rec.motive),
        "an Empty motive must take the proof of Empty",
    )
    if not isinstance(whnf(cod, st), Sort):
        st.fail(term_line(rec.motive), "an Empty motive must return Prop or Type n")
    st.trace.note("Empty has no methods. It may return any sort, because there is no proof to inspect.")
    target, target_ty = infer(rec.target, ctx, st)
    conv(target_ty, Const("Empty", rec.line), ctx, st, term_line(rec.target))
    result = App(motive, target, rec.line)
    return Rec("Empty", motive, [], target, rec.line), result


def iota_empty(rec, st):
    """A `REC Empty` does not compute to a method body.

    `Empty` has no constructor, so the target is never a constructor and
    the trace does not print an iota line. If the target itself computed
    one step, return a `REC` whose target is that computed term.
    Otherwise return None.
    """
    target = whnf(rec.target, st)
    if target is not rec.target:
        return Rec(rec.ind, rec.motive, rec.methods, target, rec.line)
    return None


def and_family(p, q, line: int):
    return App(App(Const("And", line), p, line), q, line)


def and_conj_method_type(motive, big_p, big_q, line: int):
    """The type of the `conj` method.

    The type is `FORALL (p : Pa), FORALL (q : Qa), motive (conj Pa Qa p q)`.
    `Pa` is the argument `big_p` and `Qa` is the argument `big_q`. `motive`,
    `Pa`, and `Qa` are written outside the binders `p` and `q`, so each is
    shifted when it is placed under those binders. Under both binders,
    `p` is `#1` and `q` is `#0`. The type of `q` is `Qa` shifted by 1,
    because that type sits under `p` and `Qa` itself sits outside `p`.
    The `conj` in the result shifts `Pa` and `Qa` by 2.
    """
    term = Const("conj", line)
    term = App(term, shift(big_p, 2), line)
    term = App(term, shift(big_q, 2), line)
    term = App(term, BVar(1, line), line)
    term = App(term, BVar(0, line), line)
    cod = App(shift(motive, 2), term, line)
    inner = Pi("q", shift(big_q, 1), cod, line)
    return Pi("p", big_p, inner, line)


def rule_rec_and(rec, ctx, st):
    if len(rec.methods) != 1 or rec.methods[0].ctor != "conj":
        st.fail(rec.line, "`REC And` needs one method, `METHOD conj`.")
    motive, motive_ty = infer(rec.motive, ctx, st)
    target, target_ty = infer(rec.target, ctx, st)
    target_n = whnf(target_ty, st)
    head, args = spine(target_n)
    if not isinstance(head, Const) or head.text != "And" or len(args) != 2:
        st.fail(
            rec.line,
            "the target of `REC And` must be a proof of `And Pa Qa`. Found `"
            + show(target_ty, ctx_names(ctx))
            + "`.",
        )
    big_p, big_q = args[0], args[1]
    cod, _local = _take_pi(
        motive_ty,
        and_family(big_p, big_q, rec.line),
        ctx,
        st,
        term_line(rec.motive),
        "an And motive must take the proof of And",
    )
    cod_n = whnf(cod, st)
    if not isinstance(cod_n, Sort):
        st.fail(term_line(rec.motive), "an And motive must return Prop or Type n")
    if not cod_n.is_prop:
        st.fail(
            term_line(rec.motive),
            "`And` lives in Prop and has a constructor, so eliminating it may only produce a Prop. "
            "Producing a Type would let a proof smuggle out a piece of data. "
            "`Empty` is the exception: it has no constructors.",
        )
    st.trace.note("conj method has type FORALL (p : Pa), FORALL (q : Qa), motive (conj Pa Qa p q)")
    body, _ = check(rec.methods[0].body, and_conj_method_type(motive, big_p, big_q, rec.line), ctx, st)
    result = App(motive, target, rec.line)
    methods = [Method("conj", body, rec.methods[0].line)]
    return Rec("And", motive, methods, target, rec.line), result


def iota_and(rec, st):
    target = whnf(rec.target, st)
    head, args = spine(target)
    if isinstance(head, Const) and head.text == "conj" and len(args) == 4:
        st.trace.note("iota: REC And on conj applies the method to the two halves")
        method = rec.methods[0].body
        return App(App(method, args[2], rec.line), args[3], rec.line)
    if target is not rec.target:
        return Rec(rec.ind, rec.motive, rec.methods, target, rec.line)
    return None


REC_RULES["Empty"] = rule_rec_empty
REC_RULES["And"] = rule_rec_and
IOTA["Empty"] = iota_empty
IOTA["And"] = iota_and


def self_test() -> None:
    hooks = make_hooks()
    expect_ok("examples/03/empty.txt", make_env, hooks, "proved ex_falso_nat")
    expect_ok("examples/03/and_swap.txt", make_env, hooks, "proved and_swap")
    expect_fail("examples/03/fail_prop_elim.txt", make_env, hooks, "may only produce a Prop")
    print("chapter 3: self-test ok")


def main(argv: list[str]) -> int:
    if len(argv) >= 2 and argv[1] == "--self-test":
        self_test()
        return 0
    return chapter_main(argv, make_env, make_hooks(), USAGE)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
