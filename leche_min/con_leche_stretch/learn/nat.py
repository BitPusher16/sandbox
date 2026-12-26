"""Chapter 2. Natural numbers, with the recursor written out.

Run:
    python3 -m learn.nat examples/02/add_zero_right.txt --trace
    python3 -m learn.nat examples/02/zero_add.txt
    python3 -m learn.nat --self-test

Read learn/core.py first. This file adds numbers and equality on numbers.
It does not change the rules for `FUN` and `FORALL`.

`Nat`, `zero`, `succ`, `Idnat`, and `reflnat` are built in. `install`
stores their types on the environment. They are not declarations in the
file. Chapter 4 is where a file declares an inductive itself. `Nat` and
`Idnat` are types, so each name has one leading capital. `zero`, `succ`,
and `reflnat` are lowercase.

A `REC Nat` walks one number. You write four things: a motive, a method
for `zero`, a method for `succ`, and the number. The motive is a function
of that number. Its result is the type you are building at that number.
Addition uses `FUN (k : Nat) => Nat`, because at each `k` you build a
`Nat`. The `zero` method is the value at `zero`. The `succ` method is
given the smaller number and the value already computed for that smaller
number. The checker builds that recursive call. The method does not pick
a different number and call `add` on it. A recursion whose only recursive
call is on a sub-part handed to you by the checker is called structural
recursion.

The types of those two methods are the Python functions
`nat_zero_method_type` and `nat_succ_method_type`. Chapter 4 replaces
both functions with one walk, `method_type`. The chapter 4 self-test
checks that the walk builds these same types.

`Idnat x y` has type `Type 0`. A term of type `Idnat x y` is a proof
that the numbers `x` and `y` are equal. `reflnat n` has type `Idnat n n`.

`add` is a `REC Nat` on its second argument. In `add n zero` that
argument is the constructor `zero`, so the computation step, which the
trace calls iota, returns the zero method. The zero method is `n`.
`Idnat (add n zero) n` and `Idnat n n` are the same type after that
computation, so `reflnat n` proves the equation. In `add zero n` the
second argument is the variable `n`, not `zero` and not `succ` of
something. Iota does not apply: the target is the variable `n`, and a
variable is not a constructor. The proof walks `n` with `REC Idnat`.

The computation is structural recursion. The proof that `add zero n`
equals `n` has the same shape: one case for `zero` and one case for
`succ`. That proof shape is structural induction.

https://en.wikipedia.org/wiki/Natural_number
https://en.wikipedia.org/wiki/Structural_induction
"""

from __future__ import annotations

import sys

from learn.core import (
    App,
    BVar,
    Const,
    Env,
    Hooks,
    Method,
    Pi,
    ProofError,
    Rec,
    TYPE,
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
from learn.terms import Sort, apply_many, shift, spine, term_line


# The usage string lives here so chapter 1's usage stays about chapter 1.
USAGE = "usage: python3 -m learn.nat FILE [--trace]\n       python3 -m learn.nat --self-test\n"


def install(env: Env) -> None:
    """Store `Nat`, `zero`, `succ`, `Idnat`, and `reflnat` as builtins.

    The environment is the map of names the checker already knows.
    A builtin has a type and no body. `Nat` has type `Type 0`. `zero`
    has type `Nat`. `succ` has type `Nat -> Nat`. `Idnat` has type
    `Nat -> Nat -> Type 0`. `reflnat` has type
    `FORALL (a : Nat), Idnat a a`.
    """
    nat = Const("Nat", 0)
    env.builtins["Nat"] = TYPE(0, 0)
    env.builtins["zero"] = nat
    env.builtins["succ"] = Pi("_", nat, nat, 0)
    env.builtins["Idnat"] = Pi("_", nat, Pi("_", nat, TYPE(0, 0), 0), 0)
    a = BVar(0, 0)
    equal = App(App(Const("Idnat", 0), a, 0), a, 0)
    env.builtins["reflnat"] = Pi("a", nat, equal, 0)


def make_env() -> Env:
    env = Env()
    install(env)
    return env


def parse_rec(p):
    """Parse `REC Ind MOTIVE: M METHOD c: t TARGET: v END`.

    `M`, `t`, and `v` are each a term. They are not required to be the
    same term. `Ind` is a name, such as `Nat`. Each `METHOD` line names
    one constructor and then gives the term for that case.
    """
    from learn.core import parse_term

    line = p.cur().line
    p.take_name("REC")
    ind = p.take_ident()
    p.take_name("MOTIVE")
    p.take_sym(":")
    motive = parse_term(p)
    methods = []
    while p.at_name("METHOD"):
        mline = p.cur().line
        p.take_name("METHOD")
        ctor = p.take_ident()
        p.take_sym(":")
        body = parse_term(p)
        methods.append(Method(ctor, body, mline))
    p.take_name("TARGET")
    p.take_sym(":")
    target = parse_term(p)
    p.take_name("END")
    return Rec(ind, motive, methods, target, line)


# Handlers for `REC`. Chapter 3 adds Empty and And to these tables.
REC_RULES = {}
IOTA = {}


def rule_rec(rec, ctx, st):
    if rec.ind not in REC_RULES:
        st.fail(
            rec.line,
            "this chapter can eliminate `" + rec.ind + "` only when it is Nat or Idnat.",
        )
    return REC_RULES[rec.ind](rec, ctx, st)


def step_rec(rec, st):
    if rec.ind not in IOTA:
        return None
    return IOTA[rec.ind](rec, st)


def make_hooks() -> Hooks:
    hooks = Hooks()
    hooks.term_forms["REC"] = parse_rec
    hooks.rule_rec = rule_rec
    hooks.step_rec = step_rec
    return hooks


def _take_pi(ty, expected_dom, ctx, st, line: int, why: str):
    ty_n = whnf(ty, st)
    if not isinstance(ty_n, Pi):
        st.fail(line, why)
    conv(ty_n.dom, expected_dom, ctx, st, line)
    return ty_n.cod, push(ctx, ty_n.name, ty_n.dom)


def nat_zero_method_type(motive, line: int):
    """The type of the `zero` method is `motive` applied to `zero`.

    `motive` is the motive term of the `REC`, a function of one `Nat`.
    Applying it to `zero` is the type of the value you build at `zero`.
    """
    return App(motive, Const("zero", line), line)


def nat_succ_method_type(motive, line: int):
    """The type of the `succ` method.

    The type is `FORALL (k : Nat), motive k -> motive (succ k)`. The
    second input is the result already computed at `k`. This formula
    names that input `ih`.

    `motive` is written outside both binders, so `shift` moves its free
    indexes when it is placed under them. Under `k` alone, `k` is `#0`,
    and `motive` is shifted by 1. Under `ih` and `k`, `k` is `#1` and
    `succ k` uses that `#1`. The result `motive (succ k)` shifts `motive`
    by 2.
    """
    nat = Const("Nat", line)
    ih_ty = App(shift(motive, 1), BVar(0, line), line)
    succ_k = App(Const("succ", line), BVar(1, line), line)
    cod = App(shift(motive, 2), succ_k, line)
    inner = Pi("ih", ih_ty, cod, line)
    return Pi("k", nat, inner, line)


def expect_nat_motive(motive_ty, ctx, st, line: int) -> None:
    """A `Nat` motive has type `FORALL (k : Nat), So`.

    `So` is `Prop` or `Type n`. `So` is the sort of the result you build
    at each number. Addition builds a `Nat`, and `Nat` has type `Type 0`,
    so `So` is `Type 0`.
    """
    cod, _local = _take_pi(motive_ty, Const("Nat", line), ctx, st, line, "a Nat motive must take the number")
    if not isinstance(whnf(cod, st), Sort):
        st.fail(line, "a Nat motive must return Prop or Type n")


def rule_rec_nat(rec, ctx, st):
    if len(rec.methods) != 2 or rec.methods[0].ctor != "zero" or rec.methods[1].ctor != "succ":
        st.fail(rec.line, "`REC Nat` needs `METHOD zero`, then `METHOD succ`, in that order.")
    motive, motive_ty = infer(rec.motive, ctx, st)
    expect_nat_motive(motive_ty, ctx, st, term_line(rec.motive))
    target, target_ty = infer(rec.target, ctx, st)
    conv(target_ty, Const("Nat", rec.line), ctx, st, term_line(rec.target))
    st.trace.note("zero method has type motive zero")
    zero_body, _ = check(rec.methods[0].body, nat_zero_method_type(motive, rec.line), ctx, st)
    st.trace.note("succ method has type FORALL (k : Nat), motive k -> motive (succ k)")
    succ_body, _ = check(rec.methods[1].body, nat_succ_method_type(motive, rec.line), ctx, st)
    result = App(motive, target, rec.line)
    methods = [
        Method("zero", zero_body, rec.methods[0].line),
        Method("succ", succ_body, rec.methods[1].line),
    ]
    return Rec("Nat", motive, methods, target, rec.line), result


def iota_nat(rec, st):
    """Compute a `REC Nat` whose target is a constructor. The trace calls this iota.

    When the target is `zero`, iota returns the zero method unchanged.
    When the target is `succ k`, iota returns the succ method applied to
    `k` and to a new `REC Nat` on `k`. That inner `REC` is the result
    already computed for the smaller number. When the target is not yet
    a constructor, iota returns nothing, or a `REC` on the computed
    target if the target itself took a step.
    """
    target = whnf(rec.target, st)
    head, args = spine(target)
    if isinstance(head, Const) and head.text == "zero" and len(args) == 0:
        st.trace.note("iota: REC Nat on zero returns the zero method")
        return _method(rec, "zero")
    if isinstance(head, Const) and head.text == "succ" and len(args) == 1:
        st.trace.note("iota: REC Nat on succ k applies the succ method to k and to REC on k")
        k = args[0]
        method = _method(rec, "succ")
        ih = Rec("Nat", rec.motive, rec.methods, k, rec.line)
        return App(App(method, k, rec.line), ih, rec.line)
    if target is not rec.target:
        return Rec(rec.ind, rec.motive, rec.methods, target, rec.line)
    return None


def idnat_refl_method_type(motive, line: int):
    """The type of the `reflnat` method.

    The type is `FORALL (a : Nat), motive a a (reflnat a)`. `motive` is
    written outside the binder `a`, so it is shifted by 1 under that
    binder. Under `a`, the number `a` is `#0`.
    """
    a = BVar(0, line)
    moved = shift(motive, 1)
    refl = App(Const("reflnat", line), a, line)
    cod = App(App(App(moved, a, line), a, line), refl, line)
    return Pi("a", Const("Nat", line), cod, line)


def expect_idnat_motive(motive_ty, ctx, st, line: int) -> None:
    """An `Idnat` motive has type `FORALL (x : Nat), FORALL (y : Nat), Idnat x y -> So`.

    `So` is `Prop` or `Type n`, the sort of the result you build from a
    proof that `x` equals `y`. The proof input's name is unused, so the
    type is written with `->`. Under that input, `x` is `#1` and `y` is
    `#0`.
    """
    nat = Const("Nat", line)
    cod, ctx1 = _take_pi(motive_ty, nat, ctx, st, line, "an Idnat motive must take the first number")
    cod, ctx2 = _take_pi(cod, nat, ctx1, st, line, "an Idnat motive must take the second number")
    id_xy = App(App(Const("Idnat", line), BVar(1, line), line), BVar(0, line), line)
    cod, _ctx3 = _take_pi(cod, id_xy, ctx2, st, line, "an Idnat motive must take the equality proof")
    if not isinstance(whnf(cod, st), Sort):
        st.fail(line, "an Idnat motive must return Prop or Type n")


def rule_rec_idnat(rec, ctx, st):
    if len(rec.methods) != 1 or rec.methods[0].ctor != "reflnat":
        st.fail(rec.line, "`REC Idnat` needs one method, `METHOD reflnat`.")
    motive, motive_ty = infer(rec.motive, ctx, st)
    expect_idnat_motive(motive_ty, ctx, st, term_line(rec.motive))
    target, target_ty = infer(rec.target, ctx, st)
    target_n = whnf(target_ty, st)
    head, args = spine(target_n)
    if not isinstance(head, Const) or head.text != "Idnat" or len(args) != 2:
        st.fail(rec.line, "the target of `REC Idnat` must be a proof of `Idnat x y`. Found `" + show(target_ty, ctx_names(ctx)) + "`.")
    st.trace.note("reflnat method has type FORALL (a : Nat), motive a a (reflnat a)")
    body, _ = check(rec.methods[0].body, idnat_refl_method_type(motive, rec.line), ctx, st)
    result = apply_many(motive, [args[0], args[1], target], rec.line)
    methods = [Method("reflnat", body, rec.methods[0].line)]
    return Rec("Idnat", motive, methods, target, rec.line), result


def iota_idnat(rec, st):
    """Compute a `REC Idnat` whose target is `reflnat a`. The trace calls this iota.

    Iota returns the `reflnat` method applied to `a`. There is no further
    recursive call: `reflnat` has no smaller proof inside it.
    """
    target = whnf(rec.target, st)
    head, args = spine(target)
    if isinstance(head, Const) and head.text == "reflnat" and len(args) == 1:
        st.trace.note("iota: REC Idnat on reflnat a applies the method to a")
        return App(_method(rec, "reflnat"), args[0], rec.line)
    if target is not rec.target:
        return Rec(rec.ind, rec.motive, rec.methods, target, rec.line)
    return None


def _method(rec, name: str):
    for method in rec.methods:
        if method.ctor == name:
            return method.body
    raise ProofError(rec.line, "internal: missing method " + name)


REC_RULES["Nat"] = rule_rec_nat
REC_RULES["Idnat"] = rule_rec_idnat
IOTA["Nat"] = iota_nat
IOTA["Idnat"] = iota_idnat


def self_test() -> None:
    hooks = make_hooks()
    expect_ok(
        "examples/02/add_zero_right.txt",
        make_env,
        hooks,
        "proved add_zero_right",
    )
    expect_ok("examples/02/zero_add.txt", make_env, hooks, "proved zero_add")
    expect_fail("examples/02/fail_apply_zero.txt", make_env, hooks, "only a function can be applied")
    print("chapter 2: self-test ok")


def main(argv: list[str]) -> int:
    if len(argv) >= 2 and argv[1] == "--self-test":
        self_test()
        return 0
    return chapter_main(argv, make_env, make_hooks(), USAGE)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
