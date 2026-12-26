"""The trees a proof is made of, and the two walks that move binders.

Read this file before learn/core.py.

A term is a record: a box with named fields. The parser in core.py builds
these records. The checker walks them by recursion, the same way you walk
any tree.

A binder is a `FUN` or a `FORALL` that names one variable. In the file
that variable is a word. Before the term is checked, each local word
becomes a number. `#0` is the nearest binder. `#1` is the binder outside
that, and so on. The number is called a de Bruijn index.

https://en.wikipedia.org/wiki/De_Bruijn_index

Moving a term under a new binder
--------------------------------
To move a term under a new binder is to copy it into the body of a `FUN`
or a `FORALL` that was not wrapped around it when the term was built. The
copy sits inside one more binder than the original. `shift` changes the
indexes so the copy still points at the same binders. `subst` makes the
same change to a replacement while pasting it under binders that the
replacement was written outside of.

A word has no room for that change. Start from this function. The body
`p` points at the binder `p`:

    FUN (Pa : Prop) => FUN (p : Pa) => p

Place that body under a second binder spelled with the same word:

    FUN (Pa : Prop) => FUN (p : Pa) => FUN (p : Pa) => p

The innermost word is still `p`. It now points at the binder written
just above it, the one added in the copy. The middle `p` is no longer
the binder that word reaches.

A number records how many binders sit between a use and the binder it
means, so the old meaning can be kept. Before the extra binder, the body
is `#0`, because the middle `p` is the nearest binder. The new binder
occupies `#0`, and `shift` adds one to the old free index:

    FUN (Pa : Prop) => FUN (p : Pa) => FUN (p : Pa) => #1

`#1` is the middle `p`. This body does not point at the new binder.

The checker makes this move while checking the smaller term

    FUN (Pa : Prop) => FUN (p : Pa) => p

After the words are numbers, a trace prints two different `#0`s:

    FUN (Pa : Prop) => FUN (p : #0 Pa) => #0 p

The `#0 Pa` in `(p : #0 Pa)` is the type of `p`. It sits in the domain,
outside the binder `p`, and it means `Pa`. The checker stores that type
there. The `#0 p` after `=>` is the body. It sits inside `p`, and it
means `p`. Checking the body looks the stored type up from inside `p`,
one binder deeper than the place where it was stored. `shift` by 1 turns
the stored `#0` into `#1`. From beside the body, that type is `#1 Pa`,
still `Pa`. core.py prints `#0 is p. Shift its stored type by 1.` for
that lookup. The line is in the trace from

    python3 -m learn.core examples/01/identity.txt --trace

`shift` leaves an index alone when the index points at a binder that
belongs to the term being copied. The walk carries a cutoff. The cutoff
starts at 0 and grows by 1 each time the walk enters a binder. An index
smaller than the cutoff belongs to one of those binders.

Suppose `q` is already the nearest binder, so outside the following
terms `q` is `#0`. Inside `FUN (p : Pa)`, that same `q` is `#1`, and a
body that means `p` itself is `#0`:

    FUN (p : Pa) => #1

    FUN (p : Pa) => #0

Move each term under a new binder `r`. The walk enters the body and the
cutoff becomes 1. In the first term `#1` is free at that cutoff, so it
grows to `#2`. In the second term `#0` is smaller than the cutoff, so it
stays `#0`:

    FUN (r : Pa) => FUN (p : Pa) => #2

    FUN (r : Pa) => FUN (p : Pa) => #0

`#2` is the same `q`. `#0` is still `p`. At the outside, `r` is the new
`#0`.

An index greater than or equal to the number of binders wrapped around
it points outside the term. Those are the free indexes. `shift(term,
delta)` adds `delta` to every free index. A free `#0`, at cutoff 0,
becomes `#1` under one new binder.

`subst(term, repl)` replaces `#0` with `repl` and subtracts one from
every larger free index, because the binder that `#0` pointed at is gone.
Applying a function does this to the function's body. The replacement
was written outside that body. Under a binder the walk replaces `#1`
instead of `#0`, and it shifts `repl` by the same amount.

This application sits inside `FUN (p : Pa)`, so the argument `p` is `#0`
there:

    (FUN (q : Pa) => FUN (r : Pa) => q) p

Under `r` the body stores `q` as `#1`, because `r` is `#0` and `q` is the
next binder out. `subst` replaces that `#1` with the argument, shifted by
1 while the argument is copied under `r`. The body becomes

    FUN (r : Pa) => #1

and that `#1` is the outer `p`. Pasted as `#0`, the same argument would
point at `r`.

`Prop` and `Type n` are explained in core.py.
"""

from __future__ import annotations


class Sort:
    """`Prop`, or `Type n`.

    core.py calls each of these a sort: the type of a type. `Prop` has
    type `Type 0`. `Type n` has type `Type (n+1)`. `is_prop` is true for
    `Prop`. `level` is `n` for `Type n`, and 0 for `Prop`.
    """

    def __init__(self, is_prop: bool, level: int, line: int):
        self.is_prop = is_prop
        self.level = level
        self.line = line


class BVar:
    """A local variable as a de Bruijn index.

    `index` 0 is the nearest binder. `index` 1 is the binder outside that.
    """

    def __init__(self, index: int, line: int):
        self.index = index
        self.line = line


class Name:
    """A word from the file that `bind` has not classified yet.

    `bind` in core.py replaces a Name with a BVar when the word is a local
    binder, or with a Const when the word is already defined. `text` is
    the word.
    """

    def __init__(self, text: str, line: int):
        self.text = text
        self.line = line


class Const:
    """A defined name, after `bind`.

    Chapter 1 uses this for names defined in the file. Later chapters also
    use it for constructors (`zero`, `succ`) and for an inductive (`Nat`).
    `text` is the name.
    """

    def __init__(self, text: str, line: int):
        self.text = text
        self.line = line


class Pi:
    """A function type.

    Written `FORALL (x : Aa), Bb`. When `name` is `_`, it is written `Aa -> Bb`.
    `dom` is the input type `Aa`. `cod` is the result type `Bb`. Inside `cod`,
    the binder `x` is `#0`. `Aa` in that writing is not itself a sort, so
    `x` is lowercase.
    """

    def __init__(self, name: str, dom, cod, line: int):
        self.name = name
        self.dom = dom
        self.cod = cod
        self.line = line


class Lam:
    """A function, written `FUN (x : Aa) => body`.

    `dom` is the input type `Aa`. Inside `body`, the binder `x` is `#0`.
    """

    def __init__(self, name: str, dom, body, line: int):
        self.name = name
        self.dom = dom
        self.body = body
        self.line = line


class App:
    """Apply `fn` to one `arg`. `f a b` is `App(App(f, a), b)`."""

    def __init__(self, fn, arg, line: int):
        self.fn = fn
        self.arg = arg
        self.line = line


class Method:
    """One case of a `REC`. Chapter 2 is the first chapter that builds these.

    `ctor` is the constructor name, such as `zero` or `succ`. `body` is the
    term for that case.
    """

    def __init__(self, ctor: str, body, line: int):
        self.ctor = ctor
        self.body = body
        self.line = line


class Rec:
    """A `REC`, written `REC Ind MOTIVE: M METHOD c: t TARGET: v END`.

    `ind` is the name being walked, such as `Nat`. `motive` is a function
    of the value: at each value it names the type you are building.
    `methods` is one Method per constructor. `target` is the value being
    examined. Chapter 1 builds no Rec. The record lives here so every
    chapter shares one tree shape.
    """

    def __init__(self, ind: str, motive, methods: list, target, line: int):
        self.ind = ind
        self.motive = motive
        self.methods = methods
        self.target = target
        self.line = line


class Match:
    """A `MATCH` as the parser records it.

    Chapter 5 replaces the Match with a Rec before the checker runs.
    `target` is the value being examined. `motive` is the same kind of
    function as on a Rec. `arms` is the list of branches.
    """

    def __init__(self, target, motive, arms: list, line: int):
        self.target = target
        self.motive = motive
        self.arms = arms
        self.line = line


class Arm:
    """One `match` branch, written `| ctor x y => body`.

    `names` is the list of words after the constructor, here `x` and `y`.
    There is one word per input of that constructor's method. `body` is
    the term after `=>`.
    """

    def __init__(self, ctor: str, names: list, body, line: int):
        self.ctor = ctor
        self.names = names
        self.body = body
        self.line = line


def PROP(line: int = 0) -> Sort:
    return Sort(True, 0, line)


def TYPE(level: int, line: int = 0) -> Sort:
    return Sort(False, level, line)


def term_line(term) -> int:
    return term.line


def shift(term, delta: int, cutoff: int = 0):
    """Add `delta` to every free index.

    `cutoff` is how many binders this walk has entered. An index smaller
    than `cutoff` points at one of those binders and stays unchanged. An
    index greater than or equal to `cutoff` is free and grows by `delta`.
    On a function body the walk calls itself with `cutoff + 1`.
    """
    if delta == 0:
        return term
    return _shift(term, delta, cutoff)


def _shift(term, delta: int, cutoff: int):
    if isinstance(term, BVar):
        if term.index >= cutoff:
            return BVar(term.index + delta, term.line)
        return term
    if isinstance(term, (Sort, Name, Const)):
        return term
    if isinstance(term, Pi):
        return Pi(term.name, _shift(term.dom, delta, cutoff), _shift(term.cod, delta, cutoff + 1), term.line)
    if isinstance(term, Lam):
        return Lam(term.name, _shift(term.dom, delta, cutoff), _shift(term.body, delta, cutoff + 1), term.line)
    if isinstance(term, App):
        return App(_shift(term.fn, delta, cutoff), _shift(term.arg, delta, cutoff), term.line)
    if isinstance(term, Rec):
        methods = []
        for method in term.methods:
            methods.append(Method(method.ctor, _shift(method.body, delta, cutoff), method.line))
        return Rec(
            term.ind,
            _shift(term.motive, delta, cutoff),
            methods,
            _shift(term.target, delta, cutoff),
            term.line,
        )
    if isinstance(term, Match):
        arms = []
        for arm in term.arms:
            arms.append(Arm(arm.ctor, list(arm.names), _shift(arm.body, delta, cutoff), arm.line))
        return Match(
            _shift(term.target, delta, cutoff),
            _shift(term.motive, delta, cutoff),
            arms,
            term.line,
        )
    raise TypeError("shift: unknown term")


def subst(term, repl, var: int = 0):
    """Replace the free index `#var` with `repl`.

    Every free index above `var` shrinks by one, because the binder that
    `#var` pointed at is gone. `var` starts at 0, so the first call
    replaces `#0`. On a function body the walk uses `var + 1`: from inside
    the body, the binder being replaced is one step further out.

    `repl` is written at the original call, outside the binders this walk
    has entered. When `repl` is inserted under those binders it is shifted
    by `var`, so its free indexes still point at the same outside binders.
    """
    if isinstance(term, BVar):
        if term.index == var:
            return shift(repl, var)
        if term.index > var:
            return BVar(term.index - 1, term.line)
        return term
    if isinstance(term, (Sort, Const)):
        return term
    if isinstance(term, Name):
        raise TypeError("subst ran before names were turned into indexes")
    if isinstance(term, Pi):
        return Pi(term.name, subst(term.dom, repl, var), subst(term.cod, repl, var + 1), term.line)
    if isinstance(term, Lam):
        return Lam(term.name, subst(term.dom, repl, var), subst(term.body, repl, var + 1), term.line)
    if isinstance(term, App):
        return App(subst(term.fn, repl, var), subst(term.arg, repl, var), term.line)
    if isinstance(term, Rec):
        methods = []
        for method in term.methods:
            methods.append(Method(method.ctor, subst(method.body, repl, var), method.line))
        return Rec(term.ind, subst(term.motive, repl, var), methods, subst(term.target, repl, var), term.line)
    if isinstance(term, Match):
        arms = []
        for arm in term.arms:
            arms.append(Arm(arm.ctor, list(arm.names), subst(arm.body, repl, var), arm.line))
        return Match(subst(term.target, repl, var), subst(term.motive, repl, var), arms, term.line)
    raise TypeError("subst: unknown term")


def spine(term):
    """Undo nested application. `f a b` becomes head `f` and args `[a, b]`."""
    args = []
    while isinstance(term, App):
        args.append(term.arg)
        term = term.fn
    args.reverse()
    return term, args


def apply_many(fn, args: list, line: int):
    for arg in args:
        fn = App(fn, arg, line)
    return fn


def has_unbound_name(term) -> bool:
    """True when a `Name` record is still in the tree.

    The `name` field on a Pi or a Lam is a string kept for printing. This
    function does not look at that string. It looks for Name records,
    which are words `bind` has not replaced yet.

    Chapter 5 turns a `MATCH` into a `REC` and binds the branches while
    doing so. `bind` then walks the whole definition. A tree with no Name
    records is already numbers, so that second walk returns it unchanged.
    The motive may be `FUN (k : Nat) => ...`, which keeps the string `k`
    on the function, and a branch may also use the word `k`. Returning the
    finished tree unchanged keeps that second `k` from being read as a new
    binder.
    """
    if isinstance(term, Name):
        return True
    if isinstance(term, (Sort, BVar, Const)):
        return False
    if isinstance(term, (Pi, Lam)):
        return has_unbound_name(term.dom) or has_unbound_name(_body(term))
    if isinstance(term, App):
        return has_unbound_name(term.fn) or has_unbound_name(term.arg)
    if isinstance(term, Rec):
        if has_unbound_name(term.motive) or has_unbound_name(term.target):
            return True
        for method in term.methods:
            if has_unbound_name(method.body):
                return True
        return False
    if isinstance(term, Match):
        if has_unbound_name(term.motive) or has_unbound_name(term.target):
            return True
        for arm in term.arms:
            if has_unbound_name(arm.body):
                return True
        return False
    return False


def contains_const(term, name: str) -> bool:
    if isinstance(term, Const):
        return term.text == name
    if isinstance(term, (Sort, BVar, Name)):
        return False
    if isinstance(term, (Pi, Lam)):
        return contains_const(term.dom, name) or contains_const(_body(term), name)
    if isinstance(term, App):
        return contains_const(term.fn, name) or contains_const(term.arg, name)
    if isinstance(term, Rec):
        if contains_const(term.motive, name) or contains_const(term.target, name):
            return True
        for method in term.methods:
            if contains_const(method.body, name):
                return True
        return False
    if isinstance(term, Match):
        if contains_const(term.motive, name) or contains_const(term.target, name):
            return True
        for arm in term.arms:
            if contains_const(arm.body, name):
                return True
        return False
    return False


def _body(term):
    if isinstance(term, Lam):
        return term.body
    return term.cod


def show(term, names: list | None = None, indexes: bool = False) -> str:
    """Print a term. `names[0]` is the nearest binder.

    The `proved` and `defined` lines pass `indexes=False` and print the
    binder's name. A trace passes `indexes=True` and prints `#N` together
    with that name, so the numbering is visible while you read a check.
    """
    if names is None:
        names = []
    return _show(term, names, 0, indexes)


def _show(term, names: list, prec: int, indexes: bool) -> str:
    """Print `term`, adding parentheses when a loose form sits inside a tight one.

    `prec` is how tightly the surrounding syntax binds. 0 is the loosest
    context, such as the top of the term or the right side of an arrow.
    1 is the left side of an arrow. 2 is the function being applied.
    3 is an argument. An arrow inside an argument is printed in parentheses.
    """
    if isinstance(term, Sort):
        if term.is_prop:
            return "Prop"
        return "Type " + str(term.level)
    if isinstance(term, BVar):
        label = ""
        if term.index < len(names) and names[term.index] not in ("", "_"):
            label = names[term.index]
        if indexes:
            if label:
                return "#" + str(term.index) + " " + label
            return "#" + str(term.index)
        if label:
            return label
        return "#" + str(term.index)
    if isinstance(term, Name):
        return term.text
    if isinstance(term, Const):
        return term.text
    if isinstance(term, Pi):
        if term.name == "_":
            left = _show(term.dom, names, 1, indexes)
            right = _show(term.cod, ["_"] + names, 0, indexes)
            text = left + " -> " + right
        else:
            dom = _show(term.dom, names, 0, indexes)
            cod = _show(term.cod, [term.name] + names, 0, indexes)
            text = "FORALL (" + term.name + " : " + dom + "), " + cod
        if prec > 0:
            return "(" + text + ")"
        return text
    if isinstance(term, Lam):
        dom = _show(term.dom, names, 0, indexes)
        body = _show(term.body, [term.name] + names, 0, indexes)
        text = "FUN (" + term.name + " : " + dom + ") => " + body
        if prec > 0:
            return "(" + text + ")"
        return text
    if isinstance(term, App):
        text = _show(term.fn, names, 2, indexes) + " " + _show(term.arg, names, 3, indexes)
        if prec >= 3:
            return "(" + text + ")"
        return text
    if isinstance(term, Rec):
        return "REC " + term.ind
    if isinstance(term, Match):
        return "MATCH"
    return "?"


def short(term, names: list | None = None, limit: int = 72, indexes: bool = False) -> str:
    text = show(term, names, indexes)
    if len(text) <= limit:
        return text
    return text[: limit - 3] + "..."


def self_test() -> None:
    """Check `shift` and `subst` on the indexes from the module examples.

    A free `#0`, placed under one new binder, becomes `#1`. A `#0` at
    cutoff 1 stays `#0`, because it belongs to the binder the walk has
    entered. Replacing `#0` with the constant `p` yields `p`. An index
    above the one replaced, `#1`, becomes `#0`. Under a `FUN`, the body's
    `#1` is the outer `#0`, so substitution of that outer variable puts
    `p` in the body.
    """
    # `#0` moved under one new binder becomes `#1`.
    moved = shift(BVar(0, 1), 1)
    assert isinstance(moved, BVar) and moved.index == 1
    # `#0` that already points at a binder inside the term stays `#0`.
    stayed = shift(BVar(0, 1), 1, 1)
    assert isinstance(stayed, BVar) and stayed.index == 0
    # Substituting the nearest variable pastes the replacement in.
    pasted = subst(BVar(0, 1), Const("p", 1))
    assert isinstance(pasted, Const) and pasted.text == "p"
    # An index above the one we replaced moves down by one.
    down = subst(BVar(1, 1), Const("p", 1))
    assert isinstance(down, BVar) and down.index == 0
    # Under a binder, `#1` is the variable we are replacing outside.
    # The walk calls subst on the body with var=1, so `#1` becomes the replacement.
    lam = Lam("x", PROP(), BVar(1, 1), 1)
    out = subst(lam, Const("p", 1), 0)
    assert isinstance(out, Lam) and isinstance(out.body, Const) and out.body.text == "p"
    print("terms: self-test ok")


if __name__ == "__main__":
    self_test()
