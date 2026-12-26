"""Chapter 4. You declare the inductive. The checker computes the method type.

Run:
    python3 -m learn.inductive examples/04/id_sym.txt
    python3 -m learn.inductive examples/04/zero_add.txt --trace
    python3 -m learn.inductive --self-test

Chapters 2 and 3 wrote each method type as a Python function. The `succ`
method's type was

    FORALL (k : Nat), motive k -> motive (succ k)

This chapter replaces those functions with `method_type`, which walks the
constructor's type and builds that same function type. The self-test
checks the walk against `nat_succ_method_type`, and against the `refl`
formula for `Id`.

A declaration looks like this:

    INDUCTIVE Id (Ty : Type 0) : Ty -> Ty -> Type 0 WHERE
    | refl : FORALL (a : Ty), Id Ty a a
    END

The `:` character does three jobs in that declaration.

The colon inside `(Ty : Type 0)` types the binder `Ty`. The colon after
`(Ty : Type 0)`, the one before `Ty -> Ty -> Type 0`, starts the indexes.
The colon after `| refl` starts the type of that constructor. The colon
inside `(a : Ty)` types the binder `a`. `Ty` is a type, so it has one
leading capital. `a` is a value of that type, so `a` is lowercase.
`Id` itself is a type: its sort, after the parameter, is `Type 0`.

Parentheses before the index colon are parameters. A parameter stays
fixed for one use of the inductive. `Id Nat` means `Id` with parameter
`Nat`. `refl Nat a` has type `Id Nat a a`, so the parameter in the
result is that same `Nat`.

The arrows after the index colon are indexes. The constructor's type
chooses them. In this declaration `refl` returns `Id Ty a a`, so both
indexes are `a`. A different constructor could return `Id Ty a b` with
`a` and `b` chosen independently. `Nat` has no parameters and no
indexes. After its index colon you write only `Type 0`.

A constructor argument may be the inductive itself, as in
`succ : Nat -> Nat`. The argument's type is `Nat`, so the method for
`succ` receives the smaller number. The result is also `Nat`, which is
how `succ` builds a number. What is rejected is an argument whose type
is a function that takes the inductive as input, as in
`wrap : (Bad -> Empty) -> Bad`. That argument's type is `Bad -> Empty`.
Inside that type, `Bad` stands to the left of `->`. A `REC` on `Bad`
would be handed a function that consumes a `Bad`, not a smaller `Bad`.
The name of this restriction is strict positivity.
examples/04/fail_positive.txt is the `wrap` constructor.

An inductive whose sort is `Prop`, and which has at least one
constructor, may be the target of a `REC` only when the motive returns
`Prop`. `Empty` has sort `Prop` and no constructor, so its motive may
return `Type 0` and the `REC` may build a `Nat`. Chapter 3 stated that
rule for the two builtin names. This chapter reads it off the
declaration: `prop_restricted` is true when the sort is `Prop` and the
constructor list is not empty.

https://coq.inria.fr/doc/master/refman/language/core/inductive.html
"""

from __future__ import annotations

import sys

from learn.core import (
    CtorDecl,
    CtorInfo,
    Env,
    Hooks,
    IndDecl,
    IndInfo,
    Method,
    Param,
    Pi,
    ProofError,
    Rec,
    chapter_main,
    check,
    check_program,
    conv,
    ctx_names,
    require_role,
    sort_role,
    expect_fail,
    expect_ok,
    infer,
    parse,
    push,
    whnf,
    bind,
    show,
)
from learn.nat import parse_rec
from learn.terms import (
    App,
    BVar,
    Const,
    Sort,
    apply_many,
    contains_const,
    shift,
    spine,
    subst,
    term_line,
)


USAGE = (
    "usage: python3 -m learn.inductive FILE [--trace]\n"
    "       python3 -m learn.inductive --self-test\n"
)


def make_env() -> Env:
    return Env()


def make_hooks() -> Hooks:
    hooks = Hooks()
    hooks.term_forms["REC"] = parse_rec
    hooks.decl_forms["INDUCTIVE"] = parse_inductive
    hooks.rule_rec = rule_rec
    hooks.step_rec = step_rec
    hooks.add_inductive = add_inductive
    return hooks


def parse_inductive(p) -> IndDecl:
    from learn.core import parse_term

    line = p.cur().line
    p.take_name("INDUCTIVE")
    name = p.take_ident()
    params = []
    while p.at_sym("("):
        pline = p.cur().line
        p.take_sym("(")
        if p.at_name("_"):
            pname = p.take_name("_")
        else:
            pname = p.take_ident()
        p.take_sym(":")
        pty = parse_term(p)
        p.take_sym(")")
        params.append(Param(pname, pty, pline))
    p.take_sym(":")
    family = parse_term(p)
    p.take_name("WHERE")
    ctors = []
    while p.at_sym("|"):
        p.take_sym("|")
        cline = p.cur().line
        cname = p.take_ident()
        p.take_sym(":")
        cty = parse_term(p)
        ctors.append(CtorDecl(cname, cty, cline))
    p.take_name("END")
    return IndDecl(name, params, family, ctors, line)


def param_ctx(params: list) -> list:
    """Build the context of the parameters. The nearest parameter is `#0`.

    The type stored for a parameter was checked before that parameter was
    pushed, so indexes in the stored type point only at earlier
    parameters. Lookup shifts them. That is the same rule as `rule_var`
    in core.py. One parameter `Ty : Type 0` produces the context
    `[(Ty, Type 0)]`.
    """
    ctx = []
    for param in params:
        ctx = [(param.name, param.ty)] + ctx
    return ctx


def add_inductive(decl: IndDecl, st) -> None:
    if decl.name in st.env.known():
        st.fail(decl.line, "`" + decl.name + "` is already defined")
    params = []
    locs: list[str] = []
    for param in decl.params:
        ty = bind(param.ty, locs, st)
        _elaborated, _sort = _as_sort_quiet(ty, param_ctx(params), st, "parameter `" + param.name + "`")
        require_role(st, param.name, sort_role(ty, st), param.line, show(ty, []))
        params.append(Param(param.name, ty, param.line))
        locs = [param.name] + locs
    ctx = param_ctx(params)
    family = bind(decl.family, locs, st)
    check_family(family, ctx, st, decl.line)
    formation = family
    for param in reversed(params):
        formation = Pi(param.name, param.ty, formation, decl.line)
    sort = final_sort(formation, st, decl.line)
    # The name follows the sort after the parameters. That sort is `Prop`
    # or `Type n`, so the name is a type name. `Id` is a type even though
    # its formation is a function. `Empty` is a type name even though its
    # sort is `Prop`.
    require_role(
        st,
        decl.name,
        "type",
        decl.line,
        "Prop" if sort.is_prop else show(sort, []),
    )
    nindices = count_indices(formation, len(params), st)
    info = IndInfo(decl.name, len(params), nindices, formation, sort, [], decl.line)
    # Constructors mention the inductive (`succ : Nat -> Nat`). The name has
    # to be in the environment before those types are bound.
    st.env.inds[decl.name] = info
    ctor_infos = []
    for ctor in decl.ctors:
        if ctor.name in st.env.known() or ctor.name == decl.name:
            st.fail(ctor.line, "`" + ctor.name + "` is already used")
        surface = bind(ctor.ty, locs, st)
        check_constructor(surface, decl.name, len(params), ctx, st, ctor.line)
        closed = surface
        for param in reversed(params):
            closed = Pi(param.name, param.ty, closed, ctor.line)
        require_role(st, ctor.name, sort_role(closed, st), ctor.line, show(closed, []))
        ctor_infos.append(CtorInfo(ctor.name, decl.name, closed, ctor.line))
    info.ctors = ctor_infos
    info.prop_restricted = sort.is_prop and len(ctor_infos) > 0
    for ctor in ctor_infos:
        st.env.ctors[ctor.name] = ctor


def _as_sort_quiet(term, ctx, st, why: str):
    from learn.core import as_sort

    return as_sort(term, ctx, st, why)


def check_family(family, ctx, st, line: int) -> None:
    """Check the text after the colon that starts the indexes.

    Each input of those arrows must be a type. The text must end as the
    sort `Prop` or `Type n` itself. A name whose type is that sort does
    not count. `Ty -> Ty -> Type 0` ends as `Type 0`. `Ty -> Ty -> Nat` ends
    as the name `Nat` and is rejected.
    """
    ty = family
    local = ctx
    while isinstance(ty, Pi):
        dom, _sort = _as_sort_quiet(ty.dom, local, st, "an index")
        require_role(st, ty.name, sort_role(dom, st), term_line(ty), show(dom, ctx_names(local)))
        local = push(local, ty.name, dom)
        ty = ty.cod
    if not isinstance(ty, Sort):
        st.fail(
            line,
            "the sort at the end of an inductive (after the colon) must be `Prop` or `Type n`.",
        )


def final_sort(formation, st, line: int) -> Sort:
    ty = formation
    while isinstance(whnf(ty, st), Pi):
        ty = whnf(ty, st).cod
    ty = whnf(ty, st)
    if not isinstance(ty, Sort):
        st.fail(line, "the inductive's sort must be Prop or Type n")
    return ty


def count_indices(formation, nparams: int, st) -> int:
    ty = formation
    for _ in range(nparams):
        ty = whnf(ty, st).cod
    count = 0
    while isinstance(whnf(ty, st), Pi):
        count += 1
        ty = whnf(ty, st).cod
    return count


def check_constructor(ty, ind: str, nparams: int, ctx, st, line: int) -> None:
    """Check one constructor of the inductive named `ind`.

    The type must end by returning `ind`, and each argument must be
    strictly positive. The module comment defines that restriction.
    `succ : Nat -> Nat` is allowed: the argument is `Nat`, and the result
    is `Nat`. `wrap : (Bad -> Empty) -> Bad` is rejected: the argument is
    `Bad -> Empty`, so `Bad` is the input of a function. A `REC` on `Bad`
    would receive that function, and the recursive call would not be on a
    smaller `Bad`.

    Parameters must be passed unchanged in the result. For `refl` of `Id`,
    the result is `Id Ty a a`, and `Ty` is the parameter, not an index the
    constructor may choose. An index must not contain `ind` itself.
    """
    local = ctx
    depth = 0
    cursor = ty
    while isinstance(cursor, Pi):
        if not strictly_positive(cursor.dom, ind, nparams, depth, st):
            st.fail(
                line,
                "constructor argument `" + show(cursor.dom, ctx_names(local)) + "` is not strictly positive. "
                "`" + ind + "` may occur as an argument, but not to the left of an arrow.",
            )
        dom, _sort = _as_sort_quiet(cursor.dom, local, st, "a constructor argument")
        require_role(st, cursor.name, sort_role(dom, st), term_line(cursor), show(dom, ctx_names(local)))
        local = push(local, cursor.name, dom)
        cursor = cursor.cod
        depth += 1
    head, args = spine(whnf(cursor, st))
    if not isinstance(head, Const) or head.text != ind:
        st.fail(line, "a constructor of `" + ind + "` must end by returning `" + ind + "`")
    if len(args) < nparams:
        st.fail(line, "the return type does not pass all " + str(nparams) + " parameter(s)")
    for i in range(nparams):
        expect = depth + nparams - 1 - i
        if not isinstance(args[i], BVar) or args[i].index != expect:
            st.fail(line, "pass each parameter unchanged in the constructor's return type")
    for arg in args[nparams:]:
        if contains_const(arg, ind):
            st.fail(line, "an index of `" + ind + "` cannot contain `" + ind + "` itself")
    infer(cursor, local, st)


def strictly_positive(ty, ind: str, nparams: int, depth: int, st) -> bool:
    if not contains_const(ty, ind):
        return True
    tyn = whnf(ty, st)
    head, args = spine(tyn)
    if isinstance(head, Const) and head.text == ind:
        if len(args) < nparams:
            return False
        for i in range(nparams):
            expect = depth + nparams - 1 - i
            if not isinstance(args[i], BVar) or args[i].index != expect:
                return False
        for arg in args:
            if contains_const(arg, ind):
                return False
        return True
    # A function of an inductive would be a different, heavier kind of recursion.
    # This checker keeps the simple kind: one result per sub-value.
    if isinstance(tyn, Pi):
        return False
    return False


# --- the recursor --------------------------------------------------------

def rule_rec(rec, ctx, st):
    if rec.ind not in st.env.inds:
        st.fail(rec.line, "unknown inductive `" + rec.ind + "`")
    ind = st.env.inds[rec.ind]
    motive, motive_ty = infer(rec.motive, ctx, st)
    target, target_ty = infer(rec.target, ctx, st)
    param_vals, index_vals = split_target(ind, target_ty, rec.line, ctx, st)
    check_motive(ind, motive_ty, param_vals, ctx, st, term_line(rec.motive))
    if len(rec.methods) != len(ind.ctors):
        names = []
        for ctor in ind.ctors:
            names.append(ctor.name)
        listed = ", ".join(names) if names else "none"
        st.fail(
            rec.line,
            "`" + ind.name + "` has " + str(len(ind.ctors)) + " constructor(s), so `REC` needs that many methods (" + listed + ").",
        )
    methods = []
    for ctor, method in zip(ind.ctors, rec.methods):
        if method.ctor != ctor.name:
            st.fail(method.line, "expected `METHOD " + ctor.name + "`, found `METHOD " + method.ctor + "`. Keep constructor order.")
        expected = method_type(ind, ctor, param_vals, motive, st, rec.line)
        st.trace.note("method " + ctor.name + " has type " + show(expected, ctx_names(ctx)))
        body, _ty = check(method.body, expected, ctx, st)
        methods.append(Method(ctor.name, body, method.line))
    result = apply_many(motive, index_vals + [target], rec.line)
    return Rec(rec.ind, motive, methods, target, rec.line), result


def split_target(ind: IndInfo, target_ty, line: int, ctx, st):
    head, args = spine(whnf(target_ty, st))
    if not isinstance(head, Const) or head.text != ind.name:
        st.fail(line, "the target has type `" + show(target_ty, ctx_names(ctx)) + "`, not `" + ind.name + "`")
    need = ind.nparams + ind.nindices
    if len(args) != need:
        st.fail(line, "`" + ind.name + "` expects " + str(need) + " argument(s) after the name. This type has " + str(len(args)) + ".")
    return args[: ind.nparams], args[ind.nparams :]


def check_motive(ind: IndInfo, motive_ty, param_vals, ctx, st, line: int) -> None:
    """Check the type of the motive passed to `REC`.

    The motive must take one input per index, then one input for the
    target, and then return a sort. For `Id` that shape is
    `FORALL (a : Ty), FORALL (b : Ty), Id Ty a b -> So`. `So` is `Prop`
    or `Type n`, and `So` is the sort of the result of the `REC`. For
    `Nat` there are no indexes, so the shape is `FORALL (k : Nat), So`.

    If `prop_restricted` is true, `So` must be `Prop`. That flag is set
    when the inductive's sort is `Prop` and it has at least one
    constructor. `Empty` leaves the flag false, so `So` may be `Type 0`.
    """
    index_doms = index_telescope(ind, param_vals, st)
    ty = motive_ty
    local = ctx
    for dom in index_doms:
        ty_n = whnf(ty, st)
        if not isinstance(ty_n, Pi):
            st.fail(line, "the motive of `" + ind.name + "` must take " + str(ind.nindices) + " index argument(s), then the target")
        conv(ty_n.dom, dom, local, st, line)
        local = push(local, ty_n.name, ty_n.dom)
        ty = ty_n.cod
    ty_n = whnf(ty, st)
    if not isinstance(ty_n, Pi):
        st.fail(line, "the motive must take the target after its indexes")
    family = family_under_indices(ind, param_vals)
    conv(ty_n.dom, family, local, st, line)
    result_sort = whnf(ty_n.cod, st)
    if not isinstance(result_sort, Sort):
        st.fail(line, "the motive must return Prop or Type n")
    if ind.prop_restricted and not result_sort.is_prop:
        st.fail(
            line,
            "`" + ind.name + "` lives in Prop and has a constructor, so eliminating it may only produce a Prop. "
            "Producing a Type would let a proof smuggle out a piece of data. "
            "`Empty` is the exception: it has no constructors.",
        )


def index_telescope(ind: IndInfo, param_vals, st) -> list:
    """The types of the indexes, after the parameters have been filled in.

    `formation` starts with the parameters, then the indexes, and ends in
    a sort. This walk substitutes `param_vals` for the parameters and
    returns the index types that remain. For `Id` with parameter `Nat`,
    the list is `[Nat, Nat]`: each of the two indexes has type `Nat`.
    `Nat` itself has no indexes, so the list is empty.
    """
    ty = ind.formation
    for value in param_vals:
        ty = whnf(ty, st)
        if not isinstance(ty, Pi):
            st.fail(ind.line, "internal: `" + ind.name + "` ran out of parameters")
        ty = subst(ty.cod, value)
    doms = []
    while True:
        tyn = whnf(ty, st)
        if isinstance(tyn, Sort):
            return doms
        if not isinstance(tyn, Pi):
            st.fail(ind.line, "internal: indexes of `" + ind.name + "` do not end in a sort")
        doms.append(tyn.dom)
        ty = tyn.cod


def family_under_indices(ind: IndInfo, param_vals):
    """The inductive applied to its parameters and then to its indexes.

    The result is used under the index binders. The nearest index is
    `#0`, the next is `#1`, and so on. Each parameter is shifted by the
    number of indexes, so a parameter still points outside those binders.
    For `Id` with parameter `Nat` and two indexes, the term is
    `Id Nat #1 #0`.
    """
    term = Const(ind.name, ind.line)
    n = ind.nindices
    for value in param_vals:
        term = App(term, shift(value, n), ind.line)
    for k in range(n):
        term = App(term, BVar(n - 1 - k, ind.line), ind.line)
    return term


def method_type(ind: IndInfo, ctor: CtorInfo, param_vals, motive, st, line: int):
    """Build the type of the method for one constructor.

    Chapter 2 wrote the `succ` case as

        FORALL (k : Nat), motive k -> motive (succ k)

    The walk below builds that function type from the constructor.

    1. Substitute the target's parameter values into the constructor's
       type. `Nat` has no parameters, so `succ`'s type stays `Nat -> Nat`.
       For `refl` of `Id`, the parameter `Ty` is replaced by the type from
       the target, such as `Nat`.
    2. The inputs that remain are the constructor's own arguments.
       Parameters are not in this list. For `succ` the list is one input,
       of type `Nat`.
    3. The result of the method is `motive` applied to the indexes of the
       constructor's return type, and then applied to the constructor
       applied to those arguments. `succ` returns `Nat`, which has no
       indexes, and the constructor application is `succ k`, so the result
       is `motive (succ k)`. `zero` has no arguments, and the result is
       `motive zero`.
    4. The method takes the constructor's own arguments first. After
       those, each argument whose type is this same inductive adds one
       input: `motive` applied to that smaller value. For `succ` the
       argument `k` has type `Nat`, so the added input is `motive k`.
       That input is the result already computed for `k`.

    `motive` is shifted once per new binder, by the same `shift` as in
    `nat_succ_method_type`.
    """
    ty = instantiate_params(ctor.ty, param_vals, st)
    doms = []
    cursor = ty
    while isinstance(whnf(cursor, st), Pi):
        cursor = whnf(cursor, st)
        doms.append(cursor.dom)
        cursor = cursor.cod
    ret = whnf(cursor, st)
    n = len(doms)
    head, ret_args = spine(ret)
    if not isinstance(head, Const) or head.text != ind.name:
        st.fail(line, "internal: constructor `" + ctor.name + "` does not return `" + ind.name + "`")
    indices = ret_args[ind.nparams :]
    conclusion = shift(motive, n)
    for idx in indices:
        conclusion = App(conclusion, idx, line)
    conclusion = App(conclusion, ctor_applied(ctor, param_vals, n), line)
    ih_types = []
    for i, dom in enumerate(doms):
        rec_indices = match_family(dom, ind, param_vals, i, st)
        if rec_indices is None:
            continue
        ih = shift(motive, n)
        for idx in rec_indices:
            ih = App(ih, shift(idx, n - i), line)
        ih = App(ih, BVar(n - 1 - i, line), line)
        ih_types.append(ih)
    result = shift(conclusion, len(ih_types))
    domains = list(doms)
    for j, ih in enumerate(ih_types):
        domains.append(shift(ih, j))
    for dom in reversed(domains):
        result = Pi("_", dom, result, line)
    return result


def instantiate_params(ty, param_vals, st):
    for value in param_vals:
        ty = whnf(ty, st)
        if not isinstance(ty, Pi):
            raise ProofError(term_line(ty), "internal: constructor has fewer parameters than the inductive")
        ty = subst(ty.cod, value)
    return ty


def ctor_applied(ctor: CtorInfo, param_vals, nproper: int):
    term = Const(ctor.name, ctor.line)
    for value in param_vals:
        term = App(term, shift(value, nproper), ctor.line)
    for j in range(nproper):
        term = App(term, BVar(nproper - 1 - j, ctor.line), ctor.line)
    return term


def match_family(ty, ind: IndInfo, param_vals, depth: int, st):
    """If `ty` is this inductive at the target's parameters, return the indexes.

    Otherwise return None. `depth` is how many argument binders the walk
    has entered, and the parameter values are shifted by `depth` before
    the comparison. `Nat` has no parameters and no indexes, so an argument
    of type `Nat` returns an empty list. An argument of type `Id Nat x y`
    returns the index list `x`, `y`.
    """
    if not contains_const(ty, ind.name):
        return None
    head, args = spine(whnf(ty, st))
    if not isinstance(head, Const) or head.text != ind.name:
        return None
    if len(args) != ind.nparams + ind.nindices:
        return None
    for i, value in enumerate(param_vals):
        if not try_conv(args[i], shift(value, depth), st):
            return None
    return args[ind.nparams :]


def try_conv(a, b, st) -> bool:
    saved = st.fuel
    try:
        conv(a, b, [], st, term_line(a) or 1)
        return True
    except ProofError:
        st.fuel = saved
        return False


def step_rec(rec, st):
    """Compute a `REC` whose target is a constructor. The trace calls this iota.

    The target of `add n zero` is `zero`, so iota returns the zero method,
    which is `n`. The target of `add n (succ k)` is `succ k`, so iota
    returns the succ method applied to `k` and to `add n k`. The second
    argument is a new `REC` on the smaller number. If the target is not
    yet a constructor, return None, or a `REC` on the computed target
    when the target itself took a step.
    """
    st.tick(rec.line)
    if rec.ind not in st.env.inds:
        return None
    ind = st.env.inds[rec.ind]
    target = whnf(rec.target, st)
    head, args = spine(target)
    ctor = st.env.ctors.get(head.text) if isinstance(head, Const) else None
    if ctor is None or ctor.ind != rec.ind:
        if target is rec.target:
            return None
        return Rec(rec.ind, rec.motive, rec.methods, target, rec.line)
    proper_count = ctor_proper_arity(ctor, ind, st)
    if len(args) != ind.nparams + proper_count:
        if target is rec.target:
            return None
        return Rec(rec.ind, rec.motive, rec.methods, target, rec.line)
    param_vals = args[: ind.nparams]
    proper = args[ind.nparams :]
    method = None
    for item in rec.methods:
        if item.ctor == ctor.name:
            method = item
    if method is None:
        return None
    st.trace.note("iota: rec " + rec.ind + " on " + ctor.name + " becomes that method")
    reduct = method.body
    for arg in proper:
        reduct = App(reduct, arg, rec.line)
    for ih in iota_ihs(ind, ctor, rec, param_vals, proper, st):
        reduct = App(reduct, ih, rec.line)
    return reduct


def ctor_proper_arity(ctor: CtorInfo, ind: IndInfo, st) -> int:
    ty = ctor.ty
    for _ in range(ind.nparams):
        ty = whnf(ty, st)
        if not isinstance(ty, Pi):
            return 0
        ty = ty.cod
    count = 0
    while isinstance(whnf(ty, st), Pi):
        count += 1
        ty = whnf(ty, st).cod
    return count


def iota_ihs(ind, ctor, rec, param_vals, proper, st):
    ihs = []
    ty = instantiate_params(ctor.ty, param_vals, st)
    depth = 0
    while isinstance(whnf(ty, st), Pi):
        dom = whnf(ty, st).dom
        if match_family(dom, ind, param_vals, depth, st) is not None:
            ihs.append(Rec(rec.ind, rec.motive, rec.methods, proper[depth], rec.line))
        ty = whnf(ty, st).cod
        depth += 1
    return ihs


def self_test() -> None:
    hooks = make_hooks()
    expect_ok("examples/04/id_sym.txt", make_env, hooks, "proved id_sym")
    expect_ok("examples/04/add_zero.txt", make_env, hooks, "proved add_zero_right")
    expect_ok("examples/04/zero_add.txt", make_env, hooks, "proved zero_add")
    expect_ok("examples/04/logic.txt", make_env, hooks, "proved and_swap")
    expect_fail("examples/04/fail_positive.txt", make_env, hooks, "not strictly positive")
    expect_fail("examples/04/fail_prop_elim.txt", make_env, hooks, "may only produce a Prop")
    _method_type_matches_chapter2(hooks)
    _expect_spelling(hooks, "INDUCTIVE nat : Type 0 WHERE | zero : nat END", "names a type")
    _expect_spelling(hooks, "INDUCTIVE empty : Prop WHERE END", "names a type")
    print("chapter 4: self-test ok")


def _expect_spelling(hooks, text: str, snippet: str) -> None:
    from learn.core import run_catching

    _lines, err, _trace = run_catching(text, "<spelling>", make_env(), hooks)
    if err is None:
        raise SystemExit("spelling example was accepted:\n" + text)
    if snippet not in err.message:
        raise SystemExit(text + "\nfailed with:\n" + err.message + "\nwanted:\n" + snippet)


def _method_type_matches_chapter2(hooks: Hooks) -> None:
    """Check `method_type` against the chapter 2 formulas.

    On `Nat.succ`, the walk must match `nat_succ_method_type`. On `Id.refl`,
    the walk must match `FORALL (a : Nat), motive a a (refl Nat a)`.
    Chapter 2 wrote `reflnat a` because `Idnat` has no parameter. The
    declared `Id` takes the type as a parameter, so the constructor is
    `refl Nat a`.
    """
    from learn.core import State
    from learn.nat import nat_succ_method_type

    text_file = "examples/04/add_zero.txt"
    decls = parse(open_example(text_file), text_file, hooks)
    st = State(make_env(), hooks)
    # Checking the whole file also re-runs the proof. It has to succeed.
    check_program(decls, st)
    motive = _parse_motive("FUN (k : Nat) => Nat", hooks, st)
    ind = st.env.inds["Nat"]
    succ = _ctor(ind, "succ")
    got = method_type(ind, succ, [], motive, st, 1)
    _expect_same(got, nat_succ_method_type(motive, 1), st, "method_type on Nat.succ matches the handwritten formula")
    # Chapter 2's equality is `reflnat a`. Chapter 4's equality takes the
    # type as a parameter, so the same formula is `refl Nat a`.
    id_motive = _parse_motive(
        "FUN (x : Nat) => FUN (y : Nat) => FUN (p : Id Nat x y) => Nat",
        hooks,
        st,
    )
    nat = Const("Nat", 1)
    a = BVar(0, 1)
    moved = shift(id_motive, 1)
    refl_term = App(App(Const("refl", 1), nat, 1), a, 1)
    cod = App(App(App(moved, a, 1), a, 1), refl_term, 1)
    handwritten_id = Pi("a", nat, cod, 1)
    got_id = method_type(st.env.inds["Id"], _ctor(st.env.inds["Id"], "refl"), [nat], id_motive, st, 1)
    _expect_same(got_id, handwritten_id, st, "method_type on Id.refl matches the handwritten formula")


def _parse_motive(src: str, hooks, st):
    from learn.core import Parser, lex, parse_term

    parser = Parser(lex(src + " "), "<motive>", hooks)
    motive = bind(parse_term(parser), [], st)
    infer(motive, [], st)
    return motive


def _ctor(ind, name: str):
    for ctor in ind.ctors:
        if ctor.name == name:
            return ctor
    raise SystemExit("missing constructor " + name)


def _expect_same(got, handwritten, st, what: str) -> None:
    try:
        conv(got, handwritten, [], st, 1)
    except ProofError as err:
        raise SystemExit(
            what
            + " diverged:\n"
            + show(got, [])
            + "\nvs\n"
            + show(handwritten, [])
            + "\n"
            + err.message
        ) from err
    print(what)


def open_example(rel: str) -> str:
    from learn.core import read_example

    return read_example(rel)


def main(argv: list[str]) -> int:
    if len(argv) >= 2 and argv[1] == "--self-test":
        self_test()
        return 0
    return chapter_main(argv, make_env, make_hooks(), USAGE)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
