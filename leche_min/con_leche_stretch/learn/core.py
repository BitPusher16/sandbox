"""Chapter 1. Check a dependent function.

Run:
    python3 -m learn.core examples/01/identity.txt --trace
    python3 -m learn.core --self-test

Spelling
--------
A keyword is all capitals, and at least two letters: `FUN`, `FORALL`,
`DEF`, `THEOREM`, `REC`, `MOTIVE`, `METHOD`, `TARGET`, `END`, `LET`,
`IN`, `MATCH`, `INDUCTIVE`, `WHERE`.

`Prop` and `Type` are the built-in sorts. Each has one leading capital.
`Type n` is that one family, as in `Type 0`.

A name you write is spelled from the type it has. The checker rejects
a file that breaks the spelling.

A name whose type is `Prop` or `Type n` has at least two characters:
one leading capital and then lowercase, as in `Pa`, `Nat`, `Empty`,
`Id`, or `Ty`. `Prop` and `Type` are that same shape. One capital
letter is rejected. A proposition is spelled like any other type.

Every other name is all lowercase: a proof (`p`), a value (`zero`,
`n`), a definition (`identity`). An unused binder may start with one
underscore (`_k`). `_` alone is the binder with no name.

What a file is
--------------
A definition gives a name, a type, and a body.

    THEOREM identity : FORALL (Pa : Prop), Pa -> Pa :=
      FUN (Pa : Prop) => FUN (p : Pa) => p.

The `:` after the name `identity` starts the type, and that type stops
at `:=`. The type is `FORALL (Pa : Prop), Pa -> Pa`. The body is the text
after `:=`, which is `FUN (Pa : Prop) => FUN (p : Pa) => p`. A `:` inside
parentheses does a different job: it gives the type of that binder.
`(Pa : Prop)` means the binder `Pa` has type `Prop`. `(p : Pa)` means the
binder `p` has type `Pa`. The `:` inside `:=` only marks where the body
starts.

`THEOREM` is a `DEF`. On success the checker prints `proved` for a
`THEOREM` and `defined` for a `DEF`. The checker tests the two keywords
the same way. For a `THEOREM`, the body is the proof. There is no
tactic language.

The checker asks two questions about `identity`.

1. Does the type between `identity` and `:=` have a sort as its type?
   The sorts are `Prop` and `Type n`. A term whose type is a sort is
   itself a type or a proposition. The answer is yes:
   `FORALL (Pa : Prop), Pa -> Pa` has type `Prop`.
2. Does the body after `:=` have the type written between `identity`
   and `:=`? The answer is yes: `FUN (Pa : Prop) => FUN (p : Pa) => p`
   has type `FORALL (Pa : Prop), Pa -> Pa`.

In the stacks below, `Aa : Bb` means "Aa has type Bb". That colon is part
of this comment, not a character in the file. Read the `identity`
stack from top to bottom:

    FUN (Pa : Prop) => FUN (p : Pa) => p    body of identity
      : FORALL (Pa : Prop), Pa -> Pa        answer to question 2
      : Prop                                 answer to question 1

The binder `(p : Pa)` in the body of `identity` is a shorter stack.
`p` has type `Pa`, and `Pa` has type `Prop`:

    p : Pa : Prop

`Pa` is a proposition because the type of `Pa` is the sort `Prop`.
`p` is a proof of `Pa` because the type of `p` is the proposition `Pa`.
The body of `identity` is a proof because its type is
`FORALL (Pa : Prop), Pa -> Pa`, and the type of that `FORALL` is `Prop`.

For a function type `Aa -> Bb`: when `Bb` has type `Prop`, `Aa -> Bb` has
type `Prop`. `Pa` has type `Prop`, so `Pa -> Pa` has type `Prop`.
In `FORALL (Pa : Prop), Pa -> Pa`, the input type is `Prop` and the result
type is `Pa -> Pa`. `Prop` has type `Type 0`. `Pa -> Pa` has type `Prop`.
The `FORALL` takes its type from the result type, so the `FORALL` has type
`Prop`.

An ordinary type is a term whose type is `Type 0`. A value is a term
whose type is an ordinary type. Chapter 2 adds numbers. In that
chapter, `zero` has type `Nat`, and `Nat` has type `Type 0`:

    zero : Nat : Type 0

`Prop` has type `Type 0`. `Type n` has type `Type (n+1)`, so `Type 0`
has type `Type 1`. For `Aa -> Bb`, when `Aa` has type `Type i` and `Bb`
has type `Type j`, `Aa -> Bb` has type `Type` at the higher of i and j.
In `Type 0 -> Type 0` the input type and the result type are both
`Type 0`. `Type 0` has type `Type 1`, so both levels are 1, and the
arrow has type `Type 1`:

    FUN (Ty : Type 0) => Ty
      : Type 0 -> Type 0
      : Type 1

For `Aa -> Bb`, when `Aa` has type `Prop` and `Bb` has type `Type j`,
`Aa -> Bb` has type `Type j`. Bind `Pa` with `(Pa : Prop)`. Then `Pa` has
type `Prop` and `Nat` has type `Type 0`, so `Pa -> Nat` has type
`Type 0`.

In `FORALL (Ty : Type 0), Ty` the result type is `Ty`, and `Ty` has type
`Type 0`. The input type is `Type 0`, and `Type 0` has type `Type 1`.
The higher of level 0 and level 1 is 1, so `FORALL (Ty : Type 0), Ty`
has type `Type 1`. Earlier, `FORALL (Pa : Prop), Pa -> Pa` has type
`Prop` because its result type has type `Prop`. The level of the
input `Prop` is not used. Ignoring the input level when the result
type has type `Type 0` would give `FORALL (Ty : Type 0), Ty` the type
`Type 0`. The definition below writes that `Type 0` between the name
`Bad` and `:=`. `Bad` is a type name because that written type is
`Type 0`:

    DEF Bad : Type 0 :=
      FORALL (Ty : Type 0), Ty.

The body of `Bad` has type `Type 1`. The second question, asked of
`Bad`, is whether that body has the written type `Type 0`. The body
has type `Type 1`, so the check fails. A checker that gave
`FORALL (Ty : Type 0), Ty` the type `Type 0` would be inconsistent
(Girard's paradox).

https://en.wikipedia.org/wiki/Girard%27s_paradox

How a check proceeds
--------------------
1. The lexer turns the file into words.
2. The parser turns the words into a tree of records from terms.py.
3. `bind` turns local names into `#N` and global names into constants.
4. `infer` walks the body and returns the body's type. `check` asks
   `infer` for that type. `conv` compares it with the type written
   between the definition's name and `:=`.
5. `conv` runs `whnf` on each type, then compares the trees. `whnf`
   computes at the root of a term and stops. When the root is a `FUN`
   applied to a value, `whnf` substitutes the value into the body.
   The trace calls that step beta. In this chapter beta is the only
   computation.

Every binder writes its type in the file, as in `FUN (p : Pa)`. The
checker does not invent a type that the file omitted.

`Hooks`, the class below, is where a later chapter registers extra
syntax and extra rules. Chapter 1 leaves every field unset, so a use
of `REC` fails and the message names chapter 2.
"""

from __future__ import annotations

import os
import sys

from learn.terms import (
    PROP,
    TYPE,
    App,
    BVar,
    Const,
    Lam,
    Match,
    Method,
    Name,
    Pi,
    Rec,
    Sort,
    shift,
    short,
    show,
    has_unbound_name,
    spine,
    subst,
    term_line,
)


ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# Keywords are all caps. `Prop` and `Type` are built-in sorts: one leading
# capital, not all caps. Both are reserved, so a file cannot use them as
# variable names. `Prop` and `Type` may still be arguments (`f Prop`).
RESERVED = {
    "DEF",
    "THEOREM",
    "FUN",
    "FORALL",
    "Prop",
    "Type",
    "REC",
    "MOTIVE",
    "METHOD",
    "TARGET",
    "END",
    "INDUCTIVE",
    "WHERE",
    "LET",
    "IN",
    "MATCH",
}

# Words that close an application. `f a` stops before `METHOD` or `.`.
# `Prop` and `Type` are absent: `f Prop` and `f Type 0` are applications.
STOP_NAMES = {
    "METHOD",
    "TARGET",
    "END",
    "WHERE",
    "DEF",
    "THEOREM",
    "INDUCTIVE",
    "IN",
    "MOTIVE",
}

LATER = {
    "REC": "a recursor, introduced in chapter 2",
    "LET": "an abbreviation, introduced in chapter 5",
    "MATCH": "an abbreviation, introduced in chapter 5",
    "INDUCTIVE": "a declaration, introduced in chapter 4",
}

FUEL = 100_000
UNIVERSE_LIMIT = 16


class ProofError(Exception):
    def __init__(self, line: int, message: str):
        self.line = line
        self.message = message
        super().__init__(message)


def is_type_name(name: str) -> bool:
    """At least two characters: one leading capital, then lowercase. `Nat`, `Id`."""
    return len(name) >= 2 and name[0].isascii() and name[0].isupper() and all(
        c.isascii() and (c.islower() or c.isdigit() or c == "_") for c in name[1:]
    )


def is_plain_name(name: str) -> bool:
    """All lowercase, or one leading underscore then lowercase. `zero`, `p`, `_k`."""
    if name.startswith("_") and len(name) > 1:
        name = name[1:]
    return bool(name) and name[0].isascii() and name[0].islower() and all(
        c.isascii() and (c.islower() or c.isdigit() or c == "_") for c in name[1:]
    )


def keyword_spelling(name: str) -> str | None:
    """The reserved word `name` was aiming at, if the case is wrong."""
    for kw in RESERVED:
        if name.lower() == kw.lower() and name != kw:
            return kw
    return None


def check_written_name(name: str, line: int) -> None:
    """A written name is a type name, a lowercase name, `_k`, or `_`.

    Called for every name the file writes. `require_role` then checks that
    a leading capital is used only when the type is `Prop` or `Type n`.
    """
    hint = keyword_spelling(name)
    if hint is not None:
        if hint in ("Prop", "Type"):
            raise ProofError(line, "the built-in type is `" + hint + "`, with one leading capital.")
        raise ProofError(line, "`" + name + "` is the keyword `" + hint + "`. Keywords are all caps.")
    if name == "_":
        return
    if len(name) == 1 and name.isascii() and name.isupper():
        raise ProofError(
            line,
            "`" + name + "` is one capital letter. "
            "A type name has at least two characters: one leading capital and then lowercase, as in `Nat` or `Id`. "
            "Keywords are at least two capitals, as in `FUN` or `IN`.",
        )
    if is_type_name(name) or is_plain_name(name):
        return
    raise ProofError(
        line,
        "`" + name + "` is not a legal name. "
        "A type name has at least two characters: one leading capital and then lowercase, as in `Nat` or `Id`. "
        "A proof or a value is all lowercase, as in `p` or `zero`. "
        "A name whose type is `Prop` or `Type n` has one leading capital, as in `Pa` or `Nat`. "
        "An unused binder may start with one underscore, as in `_k`.",
    )


def role_message(name: str, role: str, shown: str) -> str | None:
    """Whether `name` is spelled for `role`.

    `role` is `type` when the type is `Prop` or `Type n`, and `plain`
    otherwise. Both sorts take one leading capital. `_` is anonymous.
    """
    if name in ("", "_"):
        return None
    if role == "type":
        if is_type_name(name):
            return None
        return (
            "`" + name + "` names a type, because its type is `" + shown + "`. "
            "A name whose type is `Prop` or `Type n` has at least two characters: "
            "one leading capital and then lowercase, as in `Pa`, `Nat`, or `Id`."
        )
    if is_plain_name(name):
        return None
    return (
        "`" + name + "` starts with a capital, so it names a type. "
        "Its type is `" + shown + "`, which is not `Prop` or `Type n`. Write the name in lowercase."
    )


def require_role(st, name: str, role: str, line: int, shown: str) -> None:
    message = role_message(name, role, shown)
    if message:
        st.fail(line, message)


def sort_role(term, st) -> str:
    """`type` if `term` computes to `Prop` or `Type n`, else `plain`."""
    term_n = whnf(term, st)
    if isinstance(term_n, Sort):
        return "type"
    return "plain"


class Trace:
    def __init__(self):
        self.lines: list[str] = []
        self.depth = 0

    def enter(self, text: str) -> None:
        self.lines.append("  " * self.depth + text)
        self.depth += 1

    def leave(self, text: str) -> None:
        self.depth = max(0, self.depth - 1)
        self.lines.append("  " * self.depth + "= " + text)

    def note(self, text: str) -> None:
        self.lines.append("  " * self.depth + text)

    def text(self) -> str:
        return "\n".join(self.lines)


class DefInfo:
    def __init__(self, name: str, ty, body, theorem: bool, line: int):
        self.name = name
        self.ty = ty
        self.body = body
        self.theorem = theorem
        self.line = line


class CtorInfo:
    def __init__(self, name: str, ind: str, ty, line: int):
        self.name = name
        self.ind = ind
        self.ty = ty
        self.line = line


class IndInfo:
    """Facts about one inductive declared in a file.

    Chapter 4 fills the fields in. Chapters 2 and 3 do not. In those
    chapters `Nat` and `And` are builtin constants, not an IndInfo.
    `nparams` and `nindices` are explained with the declaration syntax
    in learn/inductive.py.
    """

    def __init__(self, name: str, nparams: int, nindices: int, formation, sort: Sort, ctors: list, line: int):
        self.name = name
        self.nparams = nparams
        self.nindices = nindices
        self.formation = formation
        self.sort = sort
        self.ctors = ctors
        self.line = line
        self.prop_restricted = False


class Env:
    def __init__(self):
        self.defs: dict[str, DefInfo] = {}
        self.ctors: dict[str, CtorInfo] = {}
        self.inds: dict[str, IndInfo] = {}
        self.builtins: dict[str, object] = {}

    def known(self) -> set[str]:
        names = set(self.defs) | set(self.ctors) | set(self.inds) | set(self.builtins)
        return names


class Hooks:
    """Extra syntax and rules supplied by a later chapter.

    Chapter 1 leaves every field unset. `term_forms` maps a keyword such
    as `REC` to the function that parses it. `rule_rec` checks a `REC`.
    `step_rec` computes a `REC` whose target is a constructor.
    `add_inductive` checks an `INDUCTIVE` declaration. `elaborate`
    rewrites `MATCH` into `REC` before binding. Unset means the field is
    None or an empty map. It does not mean the proposition `Empty` from
    chapter 3.
    """

    def __init__(self):
        self.term_forms: dict = {}
        self.decl_forms: dict = {}
        self.rule_rec = None
        self.step_rec = None
        self.add_inductive = None
        self.elaborate = None


class State:
    def __init__(self, env: Env, hooks: Hooks):
        self.env = env
        self.hooks = hooks
        self.trace = Trace()
        self.fuel = FUEL

    def tick(self, line: int) -> None:
        self.fuel -= 1
        if self.fuel <= 0:
            self.fail(line, "ran out of fuel. Something is expanding without end.")

    def fail(self, line: int, message: str) -> None:
        raise ProofError(line, message)


class DefDecl:
    def __init__(self, name: str, ty, body, theorem: bool, line: int):
        self.name = name
        self.ty = ty
        self.body = body
        self.theorem = theorem
        self.line = line


class IndDecl:
    def __init__(self, name: str, params: list, family, ctors: list, line: int):
        self.name = name
        self.params = params
        self.family = family
        self.ctors = ctors
        self.line = line


class Param:
    def __init__(self, name: str, ty, line: int):
        self.name = name
        self.ty = ty
        self.line = line


class CtorDecl:
    def __init__(self, name: str, ty, line: int):
        self.name = name
        self.ty = ty
        self.line = line


# --- binding -------------------------------------------------------------

def bind(term, locals_: list[str], st: State):
    """Turn local words into `#N`. `locals_[0]` is the nearest binder's name.

    A word in `locals_` becomes a BVar. A word already defined becomes a
    Const. A word that is neither is an error: the message says the name
    is unknown. The binder `_` may appear in a `FUN` or a `FORALL`, and
    using the word `_` as a variable is an error.

    A tree that contains no Name records is already numbers and constants.
    Return that tree unchanged. Chapter 5 builds the `REC` for a `MATCH`
    that way, and then this function walks the whole definition. The
    motive may be written `FUN (k : Nat) => ...`, and a branch of the
    `MATCH` may also use the word `k`. The string `k` on the motive is
    only there for printing. Walking it again would treat that string as
    a new binder and reject the branch's `k` as a repeated name.
    """
    if not isinstance(term, (Name, Sort, BVar, Const)) and not has_unbound_name(term):
        return term
    if isinstance(term, Name):
        if term.text == "_":
            st.fail(term.line, "`_` is a binder you cannot mention. Give it a name if you use it.")
        for i, name in enumerate(locals_):
            if name == term.text:
                return BVar(i, term.line)
        if term.text in st.env.known():
            return Const(term.text, term.line)
        st.fail(term.line, "unknown name `" + term.text + "`. Define it before you use it.")
    if isinstance(term, (Sort, BVar, Const)):
        return term
    if isinstance(term, Pi):
        _bind_ok(term.name, locals_, st, term.line)
        return Pi(term.name, bind(term.dom, locals_, st), bind(term.cod, [term.name] + locals_, st), term.line)
    if isinstance(term, Lam):
        _bind_ok(term.name, locals_, st, term.line)
        return Lam(term.name, bind(term.dom, locals_, st), bind(term.body, [term.name] + locals_, st), term.line)
    if isinstance(term, App):
        return App(bind(term.fn, locals_, st), bind(term.arg, locals_, st), term.line)
    if isinstance(term, Rec):
        methods = []
        for method in term.methods:
            methods.append(Method(method.ctor, bind(method.body, locals_, st), method.line))
        return Rec(term.ind, bind(term.motive, locals_, st), methods, bind(term.target, locals_, st), term.line)
    if isinstance(term, Match):
        if st.hooks.elaborate is None:
            st.fail(term.line, "`match` is an abbreviation, introduced in chapter 5.")
        # Chapter 5 replaces Match before bind. Reaching here is a bug.
        st.fail(term.line, "internal: a match reached binding still as a match")
    st.fail(term_line(term), "internal: cannot bind this term")


def _bind_ok(name: str, locals_: list[str], st: State, line: int) -> None:
    if name == "_":
        return
    if name in locals_:
        st.fail(line, "`" + name + "` is already used in an outer binder. Pick another name.")
    if name in st.env.known():
        st.fail(line, "`" + name + "` is already declared. Pick another name.")
    if name in RESERVED:
        st.fail(line, "`" + name + "` is a keyword.")


def ctx_names(ctx: list) -> list[str]:
    names = []
    for item in ctx:
        names.append(item[0])
    return names


def push(ctx: list, name: str, ty) -> list:
    return [(name, ty)] + ctx


# --- reduction and conversion -------------------------------------------

def whnf(term, st: State):
    """Compute at the root of `term` and stop. Do not compute inside arguments.

    If the root is a `FUN` applied to a value, substitute the value into
    the body. The trace calls that step beta. It is the `subst` walk from
    terms.py. If the root is the name of a definition, replace the name
    with that definition's body. The trace calls that step unfold. A later
    chapter may set `hooks.step_rec` to compute a `rec` whose target is a
    constructor. The trace calls that step iota.
    """
    while True:
        st.tick(term_line(term))
        nxt = step(term, st)
        if nxt is None:
            return term
        term = nxt


def step(term, st: State):
    if isinstance(term, App):
        fn = whnf(term.fn, st)
        if isinstance(fn, Lam):
            st.trace.note("beta: substitute the argument into the function body")
            return subst(fn.body, term.arg)
        if isinstance(fn, Const) and fn.text in st.env.defs:
            st.trace.note("unfold `" + fn.text + "`")
            return App(st.env.defs[fn.text].body, term.arg, term.line)
        if fn is not term.fn:
            return App(fn, term.arg, term.line)
        return None
    if isinstance(term, Const) and term.text in st.env.defs:
        st.trace.note("unfold `" + term.text + "`")
        return st.env.defs[term.text].body
    if isinstance(term, Rec) and st.hooks.step_rec is not None:
        return st.hooks.step_rec(term, st)
    return None


def conv(a, b, ctx: list, st: State, line: int) -> None:
    """Succeed when `a` and `b` are the same tree after `whnf`.

    This is the checker's test that two types match. You cannot write
    `conv` in a file. Chapter 2 adds a type you can name, `Idnat x y`.
    A term of that type is a proof that the numbers `x` and `y` are equal.
    `conv` is what makes `reflnat n` a proof of `Idnat (add n zero) n`:
    `whnf` computes `add n zero` down to `n`, and the two `Idnat` types
    then agree.

    If one term is a `FUN` and the other is not, the body of the `FUN`
    is compared with the other term applied to a fresh `#0`. So
    `FUN (x : Aa) => f x` matches `f`. `Aa` here is not a sort, so the
    binder `x` is lowercase.
    """
    st.tick(line)
    a_n = whnf(a, st)
    b_n = whnf(b, st)
    if isinstance(a_n, Lam) and not isinstance(b_n, Lam):
        # `FUN (x : Aa) => f x` matches `f`. The fresh x is `#0`.
        body = App(shift(b_n, 1), BVar(0, line), line)
        conv(a_n.body, body, push(ctx, a_n.name, a_n.dom), st, line)
        return
    if isinstance(b_n, Lam) and not isinstance(a_n, Lam):
        body = App(shift(a_n, 1), BVar(0, line), line)
        conv(body, b_n.body, push(ctx, b_n.name, b_n.dom), st, line)
        return
    if type(a_n) is not type(b_n):
        _conv_fail(a, b, ctx, st, line)
    if isinstance(a_n, Sort):
        if a_n.is_prop and b_n.is_prop:
            return
        if (not a_n.is_prop) and (not b_n.is_prop) and a_n.level == b_n.level:
            return
        _conv_fail(a, b, ctx, st, line)
    if isinstance(a_n, BVar):
        if a_n.index != b_n.index:
            _conv_fail(a, b, ctx, st, line)
        return
    if isinstance(a_n, Const):
        if a_n.text != b_n.text:
            _conv_fail(a, b, ctx, st, line)
        return
    if isinstance(a_n, Pi):
        conv(a_n.dom, b_n.dom, ctx, st, line)
        conv(a_n.cod, b_n.cod, push(ctx, a_n.name, a_n.dom), st, line)
        return
    if isinstance(a_n, Lam):
        conv(a_n.dom, b_n.dom, ctx, st, line)
        conv(a_n.body, b_n.body, push(ctx, a_n.name, a_n.dom), st, line)
        return
    if isinstance(a_n, App):
        conv(a_n.fn, b_n.fn, ctx, st, line)
        conv(a_n.arg, b_n.arg, ctx, st, line)
        return
    if isinstance(a_n, Rec):
        if a_n.ind != b_n.ind or len(a_n.methods) != len(b_n.methods):
            _conv_fail(a, b, ctx, st, line)
        conv(a_n.motive, b_n.motive, ctx, st, line)
        conv(a_n.target, b_n.target, ctx, st, line)
        for left, right in zip(a_n.methods, b_n.methods):
            if left.ctor != right.ctor:
                _conv_fail(a, b, ctx, st, line)
            conv(left.body, right.body, ctx, st, line)
        return
    _conv_fail(a, b, ctx, st, line)


def _conv_fail(a, b, ctx, st: State, line: int) -> None:
    names = ctx_names(ctx)
    st.fail(
        line,
        "expected `" + show(b, names) + "`, found `" + show(a, names) + "`",
    )


# --- rules ---------------------------------------------------------------

def infer(term, ctx: list, st: State):
    """Return the term and the type of that term.

    `bind` has already replaced local words with `#N`. The term returned
    here is the one the rule produced, which for a `FUN` or an application
    is that same tree with its parts checked.
    """
    names = ctx_names(ctx)
    st.trace.enter("infer " + short(term, names, indexes=True))
    term_out, ty = _infer_rule(term, ctx, st)
    st.trace.leave(short(ty, names, indexes=True))
    return term_out, ty


def _infer_rule(term, ctx, st: State):
    if isinstance(term, Sort):
        return rule_sort(term, st)
    if isinstance(term, BVar):
        return rule_var(term, ctx, st)
    if isinstance(term, Const):
        return rule_const(term, st)
    if isinstance(term, Pi):
        return rule_pi(term, ctx, st)
    if isinstance(term, Lam):
        return rule_lam(term, ctx, st)
    if isinstance(term, App):
        return rule_app(term, ctx, st)
    if isinstance(term, Rec):
        if st.hooks.rule_rec is None:
            st.fail(term.line, "`REC` is a recursor, introduced in chapter 2.")
        return st.hooks.rule_rec(term, ctx, st)
    if isinstance(term, Name):
        st.fail(term.line, "internal: a name reached infer before binding")
    st.fail(term_line(term), "internal: no rule for this term")


def rule_sort(term: Sort, st: State):
    """The type of a sort. `Prop` has type `Type 0`. `Type n` has type `Type (n+1)`."""
    if term.is_prop:
        return term, TYPE(0, term.line)
    if term.level < 0 or term.level > UNIVERSE_LIMIT:
        st.fail(term.line, "`Type " + str(term.level) + "` is outside 0.." + str(UNIVERSE_LIMIT) + ".")
    return term, TYPE(term.level + 1, term.line)


def rule_var(term: BVar, ctx: list, st: State):
    """Look up `#N` in the context. `ctx[0]` is the nearest binder.

    The type stored in the context was recorded before this binder was
    pushed, so its indexes do not count the binders from this one inward.
    Shift that stored type up by `N + 1`. The indexes then point at the
    same binders from the current spot.

    For `FUN (Pa : Prop) => FUN (p : Pa) => p`, the inner variable `p` is
    `#0`. The context stored the type of `p` as `#0`, meaning `Pa`, before
    `p` was pushed. Shifting that stored type by 1 makes it `#1`, which
    is `Pa` next to `p`.
    """
    if term.index < 0 or term.index >= len(ctx):
        st.fail(term.line, "a `#N` points past the binders in scope")
    name, stored = ctx[term.index]
    ty = shift(stored, term.index + 1)
    st.trace.note("#" + str(term.index) + " is " + name + ". Shift its stored type by " + str(term.index + 1) + ".")
    return term, ty


def rule_const(term: Const, st: State):
    if term.text in st.env.defs:
        return term, st.env.defs[term.text].ty
    if term.text in st.env.ctors:
        return term, st.env.ctors[term.text].ty
    if term.text in st.env.inds:
        return term, st.env.inds[term.text].formation
    if term.text in st.env.builtins:
        return term, st.env.builtins[term.text]
    st.fail(term.line, "unknown name `" + term.text + "`")


def rule_pi(term: Pi, ctx: list, st: State):
    """A `FORALL` is a type when its input type and its result type are types.

    `as_sort` yields `s1`, the type of the input type, and `s2`, the type
    of the result type. `sort_of_pi` turns `s1` and `s2` into the sort of
    the whole `FORALL`, by the rules in the module comment.
    """
    dom, s1 = as_sort(term.dom, ctx, st, "the input of a function")
    require_role(st, term.name, sort_role(dom, st), term.line, show(dom, ctx_names(ctx)))
    cod, s2 = as_sort(term.cod, push(ctx, term.name, dom), st, "the output of a function")
    result = Pi(term.name, dom, cod, term.line)
    return result, sort_of_pi(s1, s2, term.line, st)


def rule_lam(term: Lam, ctx: list, st: State):
    """A `FUN`. Its type is `FORALL (x : Aa), Bb`.

    `Aa` is the type written on the `FUN`, and `Aa` must itself be a type.
    `Bb` is the type inferred for the body. In `Bb`, the binder `x` is `#0`.
    """
    dom, _s1 = as_sort(term.dom, ctx, st, "the type written on a function")
    require_role(st, term.name, sort_role(dom, st), term.line, show(dom, ctx_names(ctx)))
    body, body_ty = infer(term.body, push(ctx, term.name, dom), st)
    return Lam(term.name, dom, body, term.line), Pi(term.name, dom, body_ty, term.line)


def rule_app(term: App, ctx: list, st: State):
    """Apply a function. The argument must have the function's input type.

    The result type is the function's result type with `#0` replaced by
    the argument. In that result type, `#0` is the function's own binder.
    The replacement is `subst`, the same walk beta uses on a body. Here
    `subst` computes a type. Computing a term, such as `add n zero` down
    to `n` in chapter 2, is `whnf`, which runs when `conv` compares types.
    """
    fn, fn_ty = infer(term.fn, ctx, st)
    fn_ty_n = whnf(fn_ty, st)
    if not isinstance(fn_ty_n, Pi):
        st.fail(
            term.line,
            "only a function can be applied. This has type `" + show(fn_ty, ctx_names(ctx)) + "`.",
        )
    arg_term, _arg_ty = check(term.arg, fn_ty_n.dom, ctx, st)
    result_ty = subst(fn_ty_n.cod, arg_term)
    return App(fn, arg_term, term.line), result_ty


def check(term, expected, ctx: list, st: State):
    """Infer the type of `term` and require it to match `expected`.

    `expected` is the type the caller already has, such as the type
    written between a definition's name and `:=`. `conv` does the
    comparison, after `whnf` computes both types.
    """
    got_term, got_ty = infer(term, ctx, st)
    conv(got_ty, expected, ctx, st, term_line(term))
    return got_term, got_ty


def as_sort(term, ctx: list, st: State, why: str):
    """Infer `term` and require that its type is a sort, `Prop` or `Type n`.

    A term whose type is a sort is a type. `why` is the phrase put in
    front of the error, such as "the input of a function". The message
    then says that phrase must be a type, and it shows the type that was
    found.
    """
    elaborated, ty = infer(term, ctx, st)
    ty_n = whnf(ty, st)
    if not isinstance(ty_n, Sort):
        st.fail(
            term_line(term),
            why + " must be a type. The checker found `" + show(ty, ctx_names(ctx)) + "`.",
        )
    return elaborated, ty_n


def sort_of_pi(s1: Sort, s2: Sort, line: int, st: State) -> Sort:
    """The sort of a function type, from the sorts of its input and its result.

    `s1` is the type of the input type. `s2` is the type of the result
    type. These are the three cases from the module comment.

    When `s2` is `Prop`, the function type is `Prop`. The input type may
    itself be a `Type`. When `s1` is `Type i` and `s2` is `Type j`, the
    function type is `Type` at the higher of `i` and `j`. When `s1` is
    `Prop` and `s2` is `Type j`, the function type is `Type j`. Answering
    `Type j` from the result alone, the way a `Prop` result is answered,
    is the inconsistency named at the end of the module comment.
    """
    if s1.is_prop and s2.is_prop:
        return PROP(line)
    if s2.is_prop:
        return PROP(line)
    if s1.is_prop:
        return TYPE(s2.level, line)
    level = s1.level
    if s2.level > level:
        level = s2.level
    if level > UNIVERSE_LIMIT:
        st.fail(line, "this function type lives past Type " + str(UNIVERSE_LIMIT) + ".")
    return TYPE(level, line)


# --- definitions ---------------------------------------------------------

def check_def(decl: DefDecl, st: State) -> None:
    if decl.name in st.env.known():
        st.fail(decl.line, "`" + decl.name + "` is already defined")
    if decl.name in RESERVED or decl.name == "_":
        st.fail(decl.line, "`" + decl.name + "` cannot be the name of a definition")
    body = decl.body
    if st.hooks.elaborate is not None:
        body = st.hooks.elaborate(body, [], st)
    st.trace.enter("type of `" + decl.name + "`")
    ty, _sort = as_sort(bind(decl.ty, [], st), [], st, "the declared type")
    require_role(st, decl.name, sort_role(ty, st), decl.line, show(ty, []))
    st.trace.leave(short(ty, []))
    st.trace.enter("body of `" + decl.name + "`")
    body_b = bind(body, [], st)
    body_c, _ty = check(body_b, ty, [], st)
    st.trace.leave("matches")
    st.env.defs[decl.name] = DefInfo(decl.name, ty, body_c, decl.theorem, decl.line)


def check_program(decls: list, st: State) -> list[str]:
    lines = []
    for decl in decls:
        if isinstance(decl, DefDecl):
            check_def(decl, st)
            info = st.env.defs[decl.name]
            kind = "proved" if decl.theorem else "defined"
            lines.append(kind + " " + decl.name + " : " + show(info.ty, []))
        elif isinstance(decl, IndDecl):
            if st.hooks.add_inductive is None:
                st.fail(decl.line, "`INDUCTIVE` is a declaration, introduced in chapter 4.")
            st.hooks.add_inductive(decl, st)
            lines.append("INDUCTIVE " + decl.name)
        else:
            st.fail(1, "internal: unknown declaration")
    return lines


# --- lexer and parser ----------------------------------------------------

class Tok:
    def __init__(self, kind: str, text: str, line: int):
        self.kind = kind
        self.text = text
        self.line = line


def lex(text: str) -> list:
    """Turn the file text into tokens.

    A `--` comment is discarded, through the end of its line. What remains
    is names, numbers, and the symbols `:=`, `=>`, `->`, `(`, `)`, `:`,
    `,`, `.`, and `|`.
    """
    toks = []
    i = 0
    line = 1
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "\n":
            line += 1
            i += 1
            continue
        if ch == " " or ch == "\t" or ch == "\r":
            i += 1
            continue
        if ch == "-" and i + 1 < n and text[i + 1] == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch.isalpha() or ch == "_":
            start = i
            i += 1
            while i < n and (text[i].isalnum() or text[i] == "_"):
                i += 1
            toks.append(Tok("name", text[start:i], line))
            continue
        if ch.isdigit():
            start = i
            i += 1
            while i < n and text[i].isdigit():
                i += 1
            toks.append(Tok("num", text[start:i], line))
            continue
        if text.startswith(":=", i) or text.startswith("=>", i) or text.startswith("->", i):
            toks.append(Tok("sym", text[i:i + 2], line))
            i += 2
            continue
        if ch in "():,.|":
            toks.append(Tok("sym", ch, line))
            i += 1
            continue
        raise ProofError(line, "unexpected character `" + ch + "`")
    toks.append(Tok("eof", "", line))
    return toks


class Parser:
    def __init__(self, toks: list, path: str, hooks: Hooks):
        self.toks = toks
        self.i = 0
        self.path = path
        self.hooks = hooks

    def cur(self) -> Tok:
        return self.toks[self.i]

    def fail(self, message: str) -> None:
        raise ProofError(self.cur().line, message)

    def at_name(self, word: str | None = None) -> bool:
        tok = self.cur()
        if tok.kind != "name":
            return False
        if word is None:
            return True
        return tok.text == word

    def at_sym(self, text: str) -> bool:
        tok = self.cur()
        return tok.kind == "sym" and tok.text == text

    def take_name(self, word: str | None = None) -> str:
        if not self.at_name(word):
            if word is None:
                self.fail("expected a name")
            self.fail("expected `" + word + "`")
        text = self.cur().text
        self.i += 1
        return text

    def take_ident(self) -> str:
        line = self.cur().line
        name = self.take_name()
        if name in RESERVED:
            self.fail("`" + name + "` is a keyword")
        check_written_name(name, line)
        return name

    def take_sym(self, text: str) -> None:
        if not self.at_sym(text):
            self.fail("expected `" + text + "`")
        self.i += 1


def parse(text: str, path: str, hooks: Hooks) -> list:
    parser = Parser(lex(text), path, hooks)
    decls = []
    while parser.cur().kind != "eof":
        decls.append(parse_decl(parser))
    if not decls:
        raise ProofError(1, "the file has no definitions")
    return decls


def parse_decl(p: Parser):
    if p.at_name("DEF") or p.at_name("THEOREM"):
        return parse_def(p)
    if p.at_name() and p.cur().text in p.hooks.decl_forms:
        return p.hooks.decl_forms[p.cur().text](p)
    if p.at_name() and p.cur().text in LATER:
        p.fail("`" + p.cur().text + "` is " + LATER[p.cur().text] + ".")
    p.fail("expected `DEF` or `THEOREM`")


def parse_def(p: Parser) -> DefDecl:
    kind = p.take_name()
    line = p.cur().line
    name = p.take_ident()
    p.take_sym(":")
    ty = parse_term(p)
    p.take_sym(":=")
    body = parse_term(p)
    p.take_sym(".")
    return DefDecl(name, ty, body, kind == "THEOREM", line)


def parse_term(p: Parser):
    if p.at_name() and p.cur().text in p.hooks.term_forms:
        return p.hooks.term_forms[p.cur().text](p)
    if p.at_name() and p.cur().text in LATER and p.cur().text != "INDUCTIVE":
        p.fail("`" + p.cur().text + "` is " + LATER[p.cur().text] + ".")
    if p.at_name("FUN"):
        return parse_fun(p)
    if p.at_name("FORALL"):
        return parse_forall(p)
    return parse_arrow(p)


def parse_fun(p: Parser) -> Lam:
    line = p.cur().line
    p.take_name("FUN")
    p.take_sym("(")
    name = p.take_ident() if not p.at_name("_") else p.take_name("_")
    p.take_sym(":")
    dom = parse_term(p)
    p.take_sym(")")
    p.take_sym("=>")
    body = parse_term(p)
    return Lam(name, dom, body, line)


def parse_forall(p: Parser) -> Pi:
    line = p.cur().line
    p.take_name("FORALL")
    p.take_sym("(")
    name = p.take_ident() if not p.at_name("_") else p.take_name("_")
    p.take_sym(":")
    dom = parse_term(p)
    p.take_sym(")")
    p.take_sym(",")
    cod = parse_term(p)
    return Pi(name, dom, cod, line)


def parse_arrow(p: Parser):
    left = parse_app(p)
    if p.at_sym("->"):
        p.take_sym("->")
        right = parse_arrow(p)
        return Pi("_", left, right, term_line(left))
    return left


def parse_app(p: Parser):
    term = parse_atom(p)
    while can_start_arg(p):
        arg = parse_atom(p)
        term = App(term, arg, term_line(term))
    return term


def can_start_arg(p: Parser) -> bool:
    tok = p.cur()
    if tok.kind == "eof":
        return False
    if tok.kind == "sym":
        return tok.text == "("
    if tok.kind != "name":
        return False
    if tok.text in ("Prop", "Type"):
        return True
    if tok.text in STOP_NAMES or tok.text in RESERVED:
        return False
    return True


def parse_atom(p: Parser):
    if p.at_sym("("):
        p.take_sym("(")
        term = parse_term(p)
        p.take_sym(")")
        return term
    if p.at_name("Prop"):
        line = p.cur().line
        p.take_name("Prop")
        return PROP(line)
    if p.at_name("Type"):
        line = p.cur().line
        p.take_name("Type")
        if p.cur().kind != "num":
            p.fail("`Type` needs a level, as in `Type 0`")
        level = int(p.cur().text)
        p.i += 1
        if level > UNIVERSE_LIMIT:
            p.fail("`Type " + str(level) + "` is outside 0.." + str(UNIVERSE_LIMIT) + ".")
        return TYPE(level, line)
    if p.at_name() and p.cur().text in p.hooks.term_forms:
        return p.hooks.term_forms[p.cur().text](p)
    if p.at_name() and not (p.cur().text in RESERVED):
        line = p.cur().line
        text = p.take_name()
        check_written_name(text, line)
        return Name(text, line)
    if p.at_name() and p.cur().text in LATER:
        p.fail("`" + p.cur().text + "` is " + LATER[p.cur().text] + ".")
    p.fail("expected a term")


# --- running -------------------------------------------------------------

def run_text(text: str, path: str, env: Env, hooks: Hooks):
    decls = parse(text, path, hooks)
    st = State(env, hooks)
    lines = check_program(decls, st)
    return lines, st


def format_error(path: str, err: ProofError, trace: Trace | None) -> str:
    text = path + ":" + str(err.line) + ": " + err.message
    if trace is not None and trace.lines:
        text = text + "\n" + trace.text()
    return text


def run_catching(text: str, path: str, env: Env, hooks: Hooks):
    """Run the file the way `run_text` does, and keep the trace on failure.

    On success the result is the success lines, no error, and the trace.
    A spelling error, or any other ProofError while parsing, returns no
    lines, that error, and an empty trace. Parsing has not started a check,
    so there are no rule lines to show. When a check raises ProofError, the
    result is no lines, that error, and the trace up to the failing rule.
    """
    try:
        decls = parse(text, path, hooks)
    except ProofError as err:
        return None, err, Trace()
    st = State(env, hooks)
    try:
        lines = check_program(decls, st)
    except ProofError as err:
        err_trace = st.trace
        return None, err, err_trace
    return lines, None, st.trace


def chapter_main(argv: list[str], make_env, hooks: Hooks, usage: str) -> int:
    if len(argv) >= 2 and argv[1] == "--self-test":
        return 2
    if len(argv) < 2 or argv[1] in ("-h", "--help"):
        print(usage)
        return 0 if len(argv) >= 2 else 2
    path = argv[1]
    trace_on = False
    for flag in argv[2:]:
        if flag == "--trace":
            trace_on = True
        else:
            print(usage)
            return 2
    full = path if os.path.isabs(path) else os.path.join(os.getcwd(), path)
    try:
        with open(full, "r", encoding="ascii") as handle:
            text = handle.read()
    except UnicodeDecodeError:
        print(path + ":1: the file must be ASCII")
        return 1
    except OSError as err:
        print(path + ":1: " + str(err))
        return 1
    lines, err, trace = run_catching(text, path, make_env(), hooks)
    if err is not None:
        print(format_error(path, err, trace))
        return 1
    print("proof checked")
    for line in lines:
        print(line)
    if trace_on and trace is not None:
        print(trace.text())
    return 0


def empty_env() -> Env:
    return Env()


def read_example(rel: str) -> str:
    path = os.path.join(ROOT, rel)
    with open(path, "r", encoding="ascii") as handle:
        return handle.read()


def expect_ok(rel: str, make_env, hooks: Hooks, snippet: str) -> None:
    lines, err, trace = run_catching(read_example(rel), rel, make_env(), hooks)
    if err is not None:
        raise SystemExit(rel + " failed:\n" + format_error(rel, err, trace))
    blob = "\n".join(lines)
    if snippet not in blob:
        raise SystemExit(rel + " did not mention `" + snippet + "`:\n" + blob)


def expect_fail(rel: str, make_env, hooks: Hooks, snippet: str) -> None:
    lines, err, trace = run_catching(read_example(rel), rel, make_env(), hooks)
    if err is None:
        raise SystemExit(rel + " was accepted:\n" + "\n".join(lines))
    if snippet not in err.message:
        raise SystemExit(rel + " failed with:\n" + err.message + "\nwanted:\n" + snippet)


USAGE = "usage: python3 -m learn.core FILE [--trace]\n       python3 -m learn.core --self-test\n"


def _expect_spelling(text: str, snippet: str) -> None:
    _lines, err, trace = run_catching(text, "<spelling>", empty_env(), Hooks())
    if err is None:
        raise SystemExit("spelling example was accepted:\n" + text)
    if snippet not in err.message:
        raise SystemExit(text + "\nfailed with:\n" + err.message + "\nwanted:\n" + snippet + "\n" + format_error("<spelling>", err, trace))


def self_test() -> None:
    from learn.terms import self_test as terms_self_test

    terms_self_test()
    hooks = Hooks()
    expect_ok("examples/01/identity.txt", empty_env, hooks, "proved identity : FORALL (Pa : Prop), Pa -> Pa")
    expect_ok("examples/01/identity_type.txt", empty_env, hooks, "defined identity_type : Type 0 -> Type 0")
    expect_ok("examples/01/apply_id.txt", empty_env, hooks, "proved apply_id")
    expect_fail("examples/01/fail_apply.txt", empty_env, hooks, "only a function can be applied")
    expect_fail("examples/01/fail_impredicative.txt", empty_env, hooks, "expected")
    expect_fail("examples/01/fail_unknown.txt", empty_env, hooks, "unknown name")
    _spell = _expect_spelling
    _spell("THEOREM t : FORALL (P : Prop), P -> P := FUN (P : Prop) => FUN (p : P) => p.", "one capital letter")
    _spell("THEOREM t : FORALL (Pa : Prop), Pa -> Pa := fun (Pa : Prop) => FUN (p : Pa) => p.", "keyword `FUN`")
    _spell("THEOREM t : FORALL (pa : Prop), pa -> pa := FUN (pa : Prop) => FUN (p : pa) => p.", "names a type")
    _spell("DEF bad : Prop := bad.", "names a type")
    _spell("DEF bad : FORALL (ty : Type 0), ty := FUN (ty : Type 0) => ty.", "names a type")
    _spell(
        "DEF bad : FORALL (Ty : Type 0), Ty := FUN (Ty : Type 0) => FUN (Value : Ty) => Value.",
        "lowercase",
    )
    _spell("DEF bad : prop := bad.", "built-in type is `Prop`")
    # Eta: `FUN (Pr : Prop) => f Pr` matches `f` when f : Prop -> Prop.
    # The binder's type is `Prop`, so the name has one leading capital.
    # Build it in Python so this chapter's files stay free of the trick.
    env = empty_env()
    st = State(env, hooks)
    prop = PROP(1)
    arrow = Pi("_", prop, BVar(0, 1), 1)  # not closed; we only conv open terms under a context
    # Closed test: conv (FUN (Pr : Prop) => Pr) with itself is structural.
    # Eta test under an assumption f : Prop -> Prop.
    f_ty = Pi("_", PROP(1), PROP(1), 1)
    f = Const("f", 1)
    # We compare Lam body-applied form against f by calling conv directly.
    lam = Lam("Pr", PROP(1), App(shift(f, 1), BVar(0, 1), 1), 1)
    ctx = [("f", f_ty)]
    # lam's free const f is not shifted inside Lam construction above;
    # the body uses shift(f, 1), and f is a Const so shift is a no-op. Good.
    conv(lam, f, ctx, st, 1)
    print("chapter 1: self-test ok")


def main(argv: list[str]) -> int:
    if len(argv) >= 2 and argv[1] == "--self-test":
        self_test()
        return 0
    return chapter_main(argv, empty_env, Hooks(), USAGE)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
