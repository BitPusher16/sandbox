#!/usr/bin/env python3
"""A small constructive proof checker you can read and change.

Run:
    python con_leche_min.py my_proof.txt
    python con_leche_min.py my_proof.txt --dump-layers build/my_proof
    python con_leche_min.py --syntax
    python con_leche_min.py --grammar

The file must be ASCII. The checker prints a success report, or
`file:line: explanation` for the line that failed.

Who it is written for
---------------------
An undergraduate who has seen functions, induction, and a typed
programming language. Words from logic are explained where they are
used. The files in examples/ are the shortest way in: each one is a
complete proof file, or a complete rejection, with a comment that says
what to look at. You do not need a course in type theory to change a
rule and see what breaks.

What it checks
--------------
A fragment of the Calculus of Inductive Constructions, the logic behind
Coq and (minus classical axioms) Lean. The fragment is:

  * Prop, and Type 0, Type 1, ... up to the `# UNIVERSES` ceiling you write
  * dependent functions (FORALL / ->) and lambdas (FUN)
  * strictly positive inductive types, with parameters and indices
  * recursors, written `REC ... END`, which are the only recursion

Left out on purpose, because each one is a known extra assumption or a
known way to make the logic inconsistent:

  * the axiom of choice and excluded middle
  * propositional extensionality (`(p <-> q) -> p = q`)
  * quotient types
  * making Type impredicative (Girard's paradox)
  * definitional proof irrelevance
  * universe cumulativity and universe polymorphism

Prop is impredicative: a function into Prop is itself a Prop, no matter
how big the input is. Type is predicative: a function between Types
lives at the higher of the two universe levels. That split is the Calculus of
Constructions (Coquand and Huet, 1988). Inductive types and recursors
are the step from that calculus to CIC (Paulin-Mohring).

Consistency sits inside the same set theory the Lean checker con-leche
uses as its model: ZF without the axiom of infinity and without choice,
plus a chain of universes large enough to hold the types you write
(Grothendieck universes, in the form con-leche uses). This file does not
contain that proof. It is a small implementation of a fragment that
model interprets. A proof file only says how high its universe levels
go, with `# UNIVERSES N`. See AGENTS_LOG.md.

https://en.wikipedia.org/wiki/Calculus_of_constructions
https://en.wikipedia.org/wiki/Calculus_of_inductive_constructions
https://en.wikipedia.org/wiki/Girard%27s_paradox
https://github.com/leanprover/con-leche
https://leanprover.github.io/theorem_proving_in_lean4/Axioms-and-Computation/

Layers
------
Three passes. Each one reads a whole proof and writes the next proof.
`--dump-layers` writes each of those proofs twice: `name.levelN.txt` is
a proof file, and `name.levelN.tree.txt` is the same proof as a tree.
Checking a dumped `.txt` file starts at that file's `# LEVEL` and does
not look back at the original. The tree file is not a proof.

  Level 2   `elaborate`. Names, `LET`, and `MATCH`. `LET` becomes
            `(FUN (x : Ty) => body) value`. `MATCH` becomes `REC`.
            The output is a level-1 proof. Match questions are answered
            by `ElabAsk`, a copy of the kernel, not by `Kernel` itself.
  Level 1   `bind_names`. Names, functions, application, and `REC`.
            Local names become `#N` (`#0`, `#1`, ...). A de Bruijn
            index is a `#N`. The output is a level-0 proof.
            `resolve_level1` does this pass.
  Level 0   `check_program` and `Kernel`. Locals are `#N`. This is the
            pass that accepts or rejects the proof file. It links
            globals with `resolve_level0`.

A file's `# LEVEL` says which pass runs first. A level-2 file
runs all three. A level-0 file runs only the kernel. Only level 0 is
trusted. The earlier passes can turn a good proof into a bad one, and
the kernel will reject it. They cannot add an axiom.

A `#N` is a distance to a binder, so the kernel never has to rename
variables. `#0` is the nearest binder. A de Bruijn index is a `#N`.

https://en.wikipedia.org/wiki/De_Bruijn_index
https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf

Grammar (every `# LEVEL`, ASCII)
----------------------------
    # LEVEL N
    # UNIVERSES N
    INDUCTIVE Name (x : Ty) ... : Ind -> Sort WHERE
    | ctor : Ty
    DEF name : Ty := term
    THEOREM name : Ty := term

    term:  FUN (x : Ty) => term
           FORALL (x : Ty), term
           Ty -> Uy
           LET (x : Ty) := term IN term      (level 2)
           MATCH target RETURN motive WITH
           | ctor x y WITH ih => term
           END                               (level 2)
           REC Ind
             MOTIVE: term
             METHOD ctor: term
             TARGET: term
           END
           f a b
           (term)
           Prop
           Type N
           name            (levels 1 and 2; a local or a global)
           #N              (level 0 only)

`FUN`, `FORALL`, `LET`, `MATCH`, and `REC` extend as far right as they
can. `->` is right-associative and weaker than application. Application
is juxtaposition and stops at a keyword. Use parentheses around a
function that is passed as an argument: `g (FUN (x : Ty) => x)`.

A `THEOREM` is a `DEF` that is named in the success message. It does not
have to be a proof of a Prop. `add_zero_right` has type an `Id`, and
`Id` lives in `Type 0` (see examples/02_nat_add_zero.txt).

Names
-----
A keyword is all caps and at least two letters (`FUN`, `IN`, `LEVEL`,
`UNIVERSES`). A type name is at least two characters: one leading
capital, then lowercase (`Nat`, `Id`, `Pa`). `Prop` and `Type` are the
only built-in types, and they use that same spelling. `Type 0`,
`Type 1`, and so on are the one family `Type`. The headers `# LEVEL`
and `# UNIVERSES` are built in too. One capital letter is rejected.
Every other name is lowercase (`zero`, `add`, `n`). An unused binder
may start with one underscore (`_k`). The binder `_` cannot be mentioned.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass, field


# ---------------------------------------------------------------------------
# Errors
# ---------------------------------------------------------------------------

class ProofError(Exception):
    """A proof file was rejected. `line` is a 1-based line in that file."""

    def __init__(self, line: int, message: str, notes: list[str] | None = None):
        super().__init__(message)
        self.line = line
        self.message = message
        self.notes = list(notes or [])


class Budget:
    """Stops conversion and unfolding if they run away.

    Well-typed terms in this fragment terminate (that is the consistency
    property), but a broken definition can still loop. The counter is a
    backstop, not a part of the logic.
    """

    def __init__(self, steps: int = 1_000_000):
        self.steps = steps

    def tick(self, line: int) -> None:
        self.steps -= 1
        if self.steps < 0:
            raise ProofError(
                line,
                "stopped because reduction went on too long. "
                "A definition may be unfolding in a circle. "
                "Recursion has to go through `REC` or `MATCH`, "
                "which only unfold when the argument is a constructor.",
            )


# ---------------------------------------------------------------------------
# Terms
#
# After resolving names, local variables are `#N`.
# Binder annotations stay on Pi and Lam so printers and errors can say
# `n` instead of only `#0`. The kernel never looks at those names.
# ---------------------------------------------------------------------------

@dataclass
class Sort:
    kind: str  # "prop" or "type"
    universe_level: int = 0  # the N in `Type N`. Not a `# LEVEL`.
    line: int = 0

    @property
    def is_prop(self) -> bool:
        return self.kind == "prop"

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Sort):
            return NotImplemented
        if self.kind != other.kind:
            return False
        return True if self.is_prop else self.universe_level == other.universe_level


def PROP(line: int = 0) -> Sort:
    return Sort("prop", 0, line)


def TYPE(universe_level: int, line: int = 0) -> Sort:
    return Sort("type", universe_level, line)


@dataclass
class BVar:
    index: int
    line: int = 0


@dataclass
class Const:
    name: str
    line: int = 0


@dataclass
class RawVar:
    """A name the parser has not yet classified as local or global."""

    name: str
    line: int = 0


@dataclass
class Pi:
    name: str
    dom: object
    cod: object
    line: int = 0


@dataclass
class Lam:
    name: str
    dom: object
    body: object
    line: int = 0


@dataclass
class App:
    fn: object
    arg: object
    line: int = 0


@dataclass
class Let:
    name: str
    ty: object
    value: object
    body: object
    line: int = 0


@dataclass
class Branch:
    ctor: str
    arg_names: list[str]
    ih_names: list[str]
    body: object
    line: int = 0


@dataclass
class Match:
    target: object
    motive: object
    branches: list[Branch]
    line: int = 0


@dataclass
class RecMethod:
    ctor: str
    body: object
    line: int = 0


@dataclass
class Rec:
    ind: str
    motive: object
    methods: list[RecMethod]
    target: object
    line: int = 0


Term = object


def term_line(t: Term) -> int:
    return getattr(t, "line", 0) or 0


# ---------------------------------------------------------------------------
# `#N` arithmetic
#
# `shift(t, d, cutoff)` adds d to every free `#N` that is >= cutoff.
# `subst(t, repl)` replaces `#0` with repl and decreases free `#N` above 0.
# Under a binder, the replacement is shifted so its free `#N` still point
# at the outer context.
#
# The identity proof in examples/01_identity.txt is the test that these
# agree with the context convention in `lookup` below.
# Same operations as in Loeh, McBride, Swierstra, "A tutorial implementation
# of a dependently typed lambda calculus":
# https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf
#
# `shift`, `subst`, `spine`, `contains_const`, and `contains_bvar` do
# arithmetic on `#N`. They do not decide a type. `Kernel` (level 0) and
# `ElabAsk` (level 2's copy of the kernel) both call them. They are not copied.
# ---------------------------------------------------------------------------

def shift(term: Term, delta: int, cutoff: int = 0) -> Term:
    if delta == 0:
        return term
    return _shift(term, delta, cutoff)


def _shift(term: Term, delta: int, cutoff: int) -> Term:
    if isinstance(term, BVar):
        if term.index >= cutoff:
            return BVar(term.index + delta, term.line)
        return term
    if isinstance(term, (Sort, Const)):
        return term
    if isinstance(term, Pi):
        return Pi(term.name, _shift(term.dom, delta, cutoff), _shift(term.cod, delta, cutoff + 1), term.line)
    if isinstance(term, Lam):
        return Lam(term.name, _shift(term.dom, delta, cutoff), _shift(term.body, delta, cutoff + 1), term.line)
    if isinstance(term, App):
        return App(_shift(term.fn, delta, cutoff), _shift(term.arg, delta, cutoff), term.line)
    if isinstance(term, Rec):
        return Rec(
            term.ind,
            _shift(term.motive, delta, cutoff),
            [RecMethod(m.ctor, _shift(m.body, delta, cutoff), m.line) for m in term.methods],
            _shift(term.target, delta, cutoff),
            term.line,
        )
    if isinstance(term, RawVar):
        raise ProofError(term.line, "internal: a name reached the kernel before it was resolved")
    if isinstance(term, (Let, Match)):
        raise ProofError(term_line(term), "internal: `LET` or `MATCH` reached the kernel")
    raise ProofError(term_line(term), f"internal: cannot shift {type(term).__name__}")


def subst(term: Term, repl: Term, var: int = 0) -> Term:
    """Replace BVar(var) with `repl`. `repl` is valid in the context outside `var`."""
    if isinstance(term, BVar):
        if term.index == var:
            return shift(repl, var)
        if term.index > var:
            return BVar(term.index - 1, term.line)
        return term
    if isinstance(term, (Sort, Const)):
        return term
    if isinstance(term, Pi):
        return Pi(term.name, subst(term.dom, repl, var), subst(term.cod, repl, var + 1), term.line)
    if isinstance(term, Lam):
        return Lam(term.name, subst(term.dom, repl, var), subst(term.body, repl, var + 1), term.line)
    if isinstance(term, App):
        return App(subst(term.fn, repl, var), subst(term.arg, repl, var), term.line)
    if isinstance(term, Rec):
        return Rec(
            term.ind,
            subst(term.motive, repl, var),
            [RecMethod(m.ctor, subst(m.body, repl, var), m.line) for m in term.methods],
            subst(term.target, repl, var),
            term.line,
        )
    raise ProofError(term_line(term), f"internal: cannot substitute into {type(term).__name__}")


def occurs_free(term: Term, n: int) -> bool:
    """`n` is a `#N`. It is not an inductive index."""
    if isinstance(term, BVar):
        return term.index == n
    if isinstance(term, (Sort, Const)):
        return False
    if isinstance(term, (Pi, Lam)):
        return occurs_free(term.dom, n) or occurs_free(term.cod if isinstance(term, Pi) else term.body, n + 1)
    if isinstance(term, App):
        return occurs_free(term.fn, n) or occurs_free(term.arg, n)
    if isinstance(term, Rec):
        return (
            occurs_free(term.motive, n)
            or any(occurs_free(m.body, n) for m in term.methods)
            or occurs_free(term.target, n)
        )
    return False


def contains_const(term: Term, name: str) -> bool:
    if isinstance(term, Const):
        return term.name == name
    if isinstance(term, (Sort, BVar)):
        return False
    if isinstance(term, (Pi, Lam)):
        child = term.cod if isinstance(term, Pi) else term.body
        return contains_const(term.dom, name) or contains_const(child, name)
    if isinstance(term, App):
        return contains_const(term.fn, name) or contains_const(term.arg, name)
    if isinstance(term, Rec):
        return (
            term.ind == name
            or contains_const(term.motive, name)
            or any(contains_const(m.body, name) for m in term.methods)
            or contains_const(term.target, name)
        )
    return False


def contains_bvar(term: Term) -> bool:
    if isinstance(term, BVar):
        return True
    if isinstance(term, (Sort, Const)):
        return False
    if isinstance(term, (Pi, Lam)):
        child = term.cod if isinstance(term, Pi) else term.body
        return contains_bvar(term.dom) or contains_bvar(child)
    if isinstance(term, App):
        return contains_bvar(term.fn) or contains_bvar(term.arg)
    if isinstance(term, Rec):
        return contains_bvar(term.motive) or any(contains_bvar(m.body) for m in term.methods) or contains_bvar(term.target)
    return False


def spine(term: Term) -> tuple[Term, list[Term]]:
    args: list[Term] = []
    while isinstance(term, App):
        args.append(term.arg)
        term = term.fn
    args.reverse()
    return term, args


def apply_many(fn: Term, args: list[Term], line: int = 0) -> Term:
    for arg in args:
        fn = App(fn, arg, line or term_line(arg))
    return fn


# ---------------------------------------------------------------------------
# Special words and symbols
#
# This table is the list. KEYWORDS and TERM_STOP are derived from it.
# `--syntax` prints it. Add a row when the language gains a mark.
# `keyword` is a reserved word. `stops` means an application does not
# continue past that token. `_` stays an identifier: the name checks
# special-case that text, and mentioning it is an error.
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Special:
    text: str
    keyword: bool
    stops: bool
    note: str


SPECIALS = (
    Special("LEVEL", True, True, "Header `# LEVEL N`, with N equal to 0, 1, or 2."),
    Special("UNIVERSES", True, True, "Header `# UNIVERSES N`, with N from 0 to 32."),
    Special("INDUCTIVE", True, True, "Declares an inductive type and its constructors."),
    Special("WHERE", True, True, "The constructors follow."),
    Special("DEF", True, True, "A named value."),
    Special("THEOREM", True, True, "A `DEF` that the success message prints."),
    Special("FUN", True, True, "A function. Parentheses are required when it is an argument."),
    Special("FORALL", True, True, "A function type that names its binder."),
    Special("LET", True, True, "A level-2 binding. Parentheses are required when it is an argument."),
    Special("IN", True, True, "Ends the body of `LET`."),
    Special("MATCH", True, True, "Level-2 elimination. Parentheses are required when it is an argument."),
    Special("RETURN", True, True, "The motive of `MATCH`."),
    Special("WITH", True, True, "Branches follow `MATCH`. On a branch, the recursive names follow."),
    Special("END", True, True, "Ends `MATCH` or `REC`."),
    Special("REC", True, True, "Elimination. Parentheses are required when it is an argument."),
    Special("MOTIVE", True, True, "The motive line of `REC`."),
    Special("METHOD", True, True, "One constructor's case in `REC`."),
    Special("TARGET", True, True, "The eliminated value in `REC`."),
    Special("Type", True, False, "Built-in type of data, written `Type N`. `f Type 0` is an application."),
    Special("Prop", True, False, "Built-in type of propositions. `f Prop` is an application."),
    Special("->", False, True, "A function type whose binder is unused. The binder is stored as `_`."),
    Special("=>", False, True, "The body of `FUN`, or the body of a `MATCH` branch."),
    Special("|", False, True, "A constructor, or a `MATCH` branch."),
    Special(":", False, True, "A type annotation."),
    Special(",", False, True, "The body of `FORALL` follows."),
    Special(")", False, True, "Closes a binder or a parenthesized term."),
    Special("(", False, False, "Opens a binder or a parenthesized term."),
    Special(":=", False, True, "The body of `DEF`, `THEOREM`, or `LET`."),
    Special("--", False, False, "A comment through the end of the line. The lexer drops it."),
    Special("#", False, True, "Starts a header: `# LEVEL` or `# UNIVERSES`."),
    Special("#N", False, False, "A level-0 local, written `#0`, `#1`, and so on."),
    Special("_", False, False, "A binder with no name. It may be repeated. Mentioning it is an error."),
)

KEYWORDS = frozenset(item.text for item in SPECIALS if item.keyword)
TERM_STOP = frozenset(item.text for item in SPECIALS if item.stops)


def syntax_text() -> str:
    """The special words and symbols, for `--syntax`."""
    lines = [
        "Words and symbols this checker treats specially.",
        "stops: an application does not continue past this token.",
        "`Type` and `Prop` are the only built-in types.",
        "",
        f"{'text':<12} {'kind':<8} {'stops':<5} meaning",
    ]
    previous = None
    for item in SPECIALS:
        kind = "keyword" if item.keyword else "symbol"
        if previous is not None and kind != previous:
            lines.append("")
        previous = kind
        stop = "yes" if item.stops else "no"
        lines.append(f"{item.text:<12} {kind:<8} {stop:<5} {item.note}")
    return "\n".join(lines)


def grammar_text() -> str:
    """The grammar, for `--grammar`.

    Rules are easier to read than a picture of this language. They
    follow the parser. `--syntax` lists the marks used here. Nothing
    generates this text from the parser.
    """
    return """\
The syntax, as rules. Each rule is a name, then the forms it allows.
name+ is one or more. name* is zero or more. name? is optional.
A file has one # LEVEL header and one # UNIVERSES header, in either order.
--syntax lists the marks and the name spelling.

comment
    -- the rest of the line
    A comment may sit between any tokens.

file
    header+ declaration+

header
    # LEVEL number
    # UNIVERSES number

declaration
    inductive
    DEF named
    THEOREM named

named
    name : term := term

inductive
    INDUCTIVE name binder* : term WHERE constructor*

constructor
    | name : term

binder
    ( name : term )          level 1 and 2. The name may be _.
    ( term )                 level 0. #N refers to a binder.

term
    FUN binder => term
    FORALL binder , term
    let
    match
    rec
    app -> term
    app

    -> is right-associative and weaker than application.
    FUN, FORALL, LET, MATCH, and REC reach as far right as they can.
    To pass one of those five as an argument, put that term in parentheses.

let                          level 2
    LET ( name : term ) := term IN term

match                        level 2
    MATCH term RETURN term WITH branch+ END

branch
    | name name* with-part? => term

with-part
    WITH name+

rec
    REC name MOTIVE : term method* TARGET : term END

method
    METHOD name : term

app
    atom+

atom
    Prop
    Type number
    ( term )
    name                     level 1 and 2
    # number                 level 0, written #0, #1, and so on.
"""


def is_type_name(name: str) -> bool:
    """At least two characters: one leading capital, then lowercase. `Nat`, `Id`."""
    return len(name) >= 2 and name[0].isascii() and name[0].isupper() and all(
        c.isascii() and (c.islower() or c.isdigit() or c == "_") for c in name[1:]
    )


def is_plain_name(name: str) -> bool:
    """All lowercase, or one leading underscore then lowercase. `zero`, `_k`."""
    if name.startswith("_") and len(name) > 1:
        name = name[1:]
    return bool(name) and name[0].isascii() and name[0].islower() and all(
        c.isascii() and (c.islower() or c.isdigit() or c == "_") for c in name[1:]
    )


def keyword_spelling(name: str) -> str | None:
    """The keyword `name` was aiming at, if the case is wrong."""
    for kw in KEYWORDS:
        if name.lower() == kw.lower() and name != kw:
            return kw
    return None


def check_written_name(name: str, line: int) -> None:
    """A written name is a type name, a lowercase name, `_k`, or `_`.

    Called from the parser for every name the file writes. `Kernel` and
    `ElabAsk` then check that a type name is used for a type. One leading
    underscore marks an unused binder (`_k`) and is still a lowercase name.
    """
    hint = keyword_spelling(name)
    if hint is not None:
        if hint in ("Prop", "Type"):
            raise ProofError(line, f"the built-in type is `{hint}`, with one leading capital.")
        raise ProofError(line, f"`{name}` is the keyword `{hint}`. Keywords are all caps.")
    if name == "_":
        return
    if len(name) == 1 and name.isascii() and name.isupper():
        raise ProofError(
            line,
            f"`{name}` is one capital letter. "
            "A type name has at least two characters: one leading capital and then lowercase, as in `Nat` or `Id`. "
            "Keywords are at least two capitals, as in `FUN` or `IN`.",
        )
    if is_type_name(name) or is_plain_name(name):
        return
    raise ProofError(
        line,
        f"`{name}` is not a legal name. "
        "A type name has at least two characters: one leading capital and then lowercase, as in `Nat` or `Id`. "
        "Any other name is all lowercase, as in `zero` or `add`. "
        "An unused binder may start with one underscore, as in `_k`.",
    )


def role_message(name: str, is_type: bool, shown: str) -> str | None:
    """Whether `name` is spelled for the type it has.

    A sort (`Prop` or `Type n`) takes a type name. Anything else takes a
    lowercase name. `_` is anonymous. `Kernel` and `ElabAsk` both call this.
    """
    if name in ("", "_"):
        return None
    if is_type:
        if is_type_name(name):
            return None
        return (
            f"`{name}` names a type, because its type is `{shown}`. "
            "A type name has at least two characters: one leading capital and then lowercase, as in `Nat` or `Id`."
        )
    if is_plain_name(name):
        return None
    return (
        f"`{name}` starts with a capital, so it names a type. "
        f"Its type is `{shown}`, which is not `Prop` or `Type n`. Write the name in lowercase."
    )


def require_role(checker, name: str, is_type: bool, line: int, shown: str) -> None:
    message = role_message(name, is_type, shown)
    if message:
        checker.fail(line, message)


@dataclass
class Tok:
    kind: str
    text: str
    line: int


class Lexer:
    def __init__(self, text: str, path: str):
        self.text = text
        self.path = path
        self.i = 0
        self.line = 1
        self.tokens: list[Tok] = []
        self._lex()
        self.pos = 0

    def _lex(self) -> None:
        s = self.text
        n = len(s)
        i = 0
        line = 1
        while i < n:
            c = s[i]
            if c == "\n":
                line += 1
                i += 1
                continue
            if c in " \t":
                i += 1
                continue
            if c == "-" and i + 1 < n and s[i + 1] == "-":
                i += 2
                while i < n and s[i] != "\n":
                    i += 1
                continue
            if c == "(" or c == ")" or c == "," or c == "|" or c == ":":
                # ":=" is two characters; a bare ":" is the annotation colon.
                if c == ":" and i + 1 < n and s[i + 1] == "=":
                    self.tokens.append(Tok(":=", ":=", line))
                    i += 2
                    continue
                self.tokens.append(Tok(c, c, line))
                i += 1
                continue
            if c == "-" and i + 1 < n and s[i + 1] == ">":
                self.tokens.append(Tok("->", "->", line))
                i += 2
                continue
            if c == "=" and i + 1 < n and s[i + 1] == ">":
                self.tokens.append(Tok("=>", "=>", line))
                i += 2
                continue
            if c == "#":
                j = i + 1
                if j < n and s[j].isdigit():
                    while j < n and s[j].isdigit():
                        j += 1
                    self.tokens.append(Tok("bvar", s[i:j], line))
                    i = j
                    continue
                self.tokens.append(Tok("#", "#", line))
                i += 1
                continue
            if c == ".":
                raise ProofError(
                    line,
                    "names do not use dots. The recursor of Nat is written "
                    "`REC Nat ... END`, not `Nat.rec`.",
                )
            if c.isalpha() or c == "_":
                j = i + 1
                while j < n and (s[j].isalnum() or s[j] == "_"):
                    j += 1
                word = s[i:j]
                kind = "kw" if word in KEYWORDS else "ident"
                self.tokens.append(Tok(kind, word, line))
                i = j
                continue
            if c.isdigit():
                j = i + 1
                while j < n and s[j].isdigit():
                    j += 1
                self.tokens.append(Tok("number", s[i:j], line))
                i = j
                continue
            extra = ""
            if ord(c) > 127:
                extra = " This checker accepts only ASCII."
            raise ProofError(line, f"unexpected character {c!r}.{extra}")
        self.line = line

    def peek(self) -> Tok | None:
        if self.pos >= len(self.tokens):
            return None
        return self.tokens[self.pos]

    def at(self, kind: str, text: str | None = None) -> bool:
        tok = self.peek()
        if tok is None or tok.kind != kind and not (kind == "kw" and tok.kind == "kw"):
            # Fall through to text checks below.
            pass
        if tok is None:
            return False
        if text is not None:
            return tok.text == text
        return tok.kind == kind or tok.text == kind

    def accept(self, text: str) -> bool:
        tok = self.peek()
        if tok is not None and tok.text == text:
            self.pos += 1
            return True
        return False

    def expect(self, text: str) -> Tok:
        tok = self.peek()
        if tok is None:
            raise ProofError(self.line, f"file ended where `{text}` was expected")
        if tok.text != text:
            raise ProofError(tok.line, f"expected `{text}`, found `{tok.text}`")
        self.pos += 1
        return tok

    def expect_ident(self) -> Tok:
        tok = self.peek()
        if tok is None:
            raise ProofError(self.line, "file ended where a name was expected")
        if tok.kind != "ident":
            raise ProofError(tok.line, f"expected a name, found `{tok.text}`")
        check_written_name(tok.text, tok.line)
        self.pos += 1
        return tok


def can_start_atom(tok: Tok | None) -> bool:
    if tok is None or tok.text in TERM_STOP:
        return False
    if tok.text in {"Type", "Prop", "("}:
        return True
    return tok.kind in {"ident", "bvar", "number"}


# ---------------------------------------------------------------------------
# Parser
# ---------------------------------------------------------------------------

@dataclass
class Param:
    name: str
    ty: Term
    line: int


@dataclass
class CtorDecl:
    name: str
    ty: Term
    line: int


@dataclass
class IndDecl:
    name: str
    params: list[Param]
    family: Term  # the term after the colon: index telescope ending in a sort
    ctors: list[CtorDecl]
    line: int
    # Filled in while checking, used when printing a later pass.
    resolved_params: list[Param] | None = None
    resolved_family: Term | None = None
    resolved_ctors: list[CtorDecl] | None = None


@dataclass
class DefDecl:
    name: str
    ty: Term
    body: Term
    is_theorem: bool
    line: int
    resolved_ty: Term | None = None
    elaborated_ty: Term | None = None
    elaborated_body: Term | None = None


@dataclass
class Program:
    level: int
    universes: int
    decls: list
    path: str


class Parser:
    def __init__(self, lx: Lexer, path: str):
        self.lx = lx
        self.path = path
        self.level = 0
        self.universes = 0

    def parse(self) -> Program:
        level = None
        universes = None
        while True:
            tok = self.lx.peek()
            if tok is None or tok.text != "#":
                break
            self.lx.expect("#")
            which = self.lx.peek()
            if which is None:
                raise ProofError(self.lx.line, "file ended in a header")
            if which.kind not in ("ident", "kw"):
                raise ProofError(which.line, f"expected `LEVEL` or `UNIVERSES`, found `{which.text}`")
            self.lx.pos += 1
            header = which.text
            if header not in ("LEVEL", "UNIVERSES"):
                hint = keyword_spelling(header)
                if hint in ("LEVEL", "UNIVERSES"):
                    raise ProofError(which.line, f"`{header}` is the keyword `{hint}`. Keywords are all caps.")
                raise ProofError(which.line, f"unknown header `# {header}` (expected `LEVEL` or `UNIVERSES`)")
            num = self.lx.peek()
            if num is None or num.kind != "number":
                raise ProofError(which.line, f"expected a number after `# {header}`")
            self.lx.pos += 1
            value = int(num.text)
            if header == "LEVEL":
                if value not in (0, 1, 2):
                    raise ProofError(which.line, "`# LEVEL` must be 0, 1, or 2")
                level = value
            else:
                if value < 0 or value > 32:
                    raise ProofError(which.line, "`# UNIVERSES` must be between 0 and 32")
                universes = value
        if level is None:
            raise ProofError(1, "missing `# LEVEL N`, where N is 0, 1, or 2")
        if universes is None:
            raise ProofError(1, "missing `# UNIVERSES N`, the highest universe level (`Type N`) this file may write")
        self.level = level
        self.universes = universes
        decls = []
        while self.lx.peek() is not None:
            decls.append(self.parse_decl())
        if not decls:
            raise ProofError(1, "the file has headers but no definitions")
        return Program(level, universes, decls, self.path)

    def parse_decl(self):
        tok = self.lx.peek()
        if tok is None:
            raise ProofError(self.lx.line, "expected a declaration")
        if tok.text == "INDUCTIVE":
            return self.parse_inductive()
        if tok.text in {"DEF", "THEOREM"}:
            return self.parse_def()
        raise ProofError(tok.line, f"expected `INDUCTIVE`, `DEF`, or `THEOREM`, found `{tok.text}`")

    def parse_inductive(self) -> IndDecl:
        start = self.lx.expect("INDUCTIVE")
        name = self.lx.expect_ident()
        params: list[Param] = []
        while self.lx.accept("("):
            params.append(self.parse_param())
        self.lx.expect(":")
        family = self.parse_term()
        self.lx.expect("WHERE")
        ctors: list[CtorDecl] = []
        while self.lx.accept("|"):
            ctor = self.lx.expect_ident()
            self.lx.expect(":")
            ty = self.parse_term()
            ctors.append(CtorDecl(ctor.text, ty, ctor.line))
        return IndDecl(name.text, params, family, ctors, start.line)

    def parse_param(self) -> Param:
        """Inside an already-consumed '('."""
        tok = self.lx.peek()
        if tok is None:
            raise ProofError(self.lx.line, "unfinished parameter")
        # `(name : Ty)` or, at `# LEVEL` 0, `(Ty)`.
        if tok.kind == "ident" and self._lookahead_is_colon():
            if self.level == 0:
                raise ProofError(tok.line, "level 0 binders have no names. Write `(Type 0)`, not `(Ty : Type 0)`.")
            name = self.lx.expect_ident()
            self.lx.expect(":")
            ty = self.parse_term()
            self.lx.expect(")")
            self._check_binder_name(name.text, name.line)
            return Param(name.text, ty, name.line)
        if self.level != 0:
            raise ProofError(tok.line, "write a parameter as `(name : Ty)`")
        ty = self.parse_term()
        self.lx.expect(")")
        return Param("_", ty, tok.line)

    def _lookahead_is_colon(self) -> bool:
        # ident followed by ':' (not ':=', which the lexer already split apart)
        if self.lx.pos + 1 >= len(self.lx.tokens):
            return False
        return self.lx.tokens[self.lx.pos + 1].text == ":"

    def parse_def(self) -> DefDecl:
        kw = self.lx.peek()
        assert kw is not None
        self.lx.pos += 1
        name = self.lx.expect_ident()
        self.lx.expect(":")
        ty = self.parse_term()
        self.lx.expect(":=")
        body = self.parse_term()
        return DefDecl(name.text, ty, body, kw.text == "THEOREM", kw.line)

    def parse_term(self) -> Term:
        tok = self.lx.peek()
        if tok is None:
            raise ProofError(self.lx.line, "expected a term")
        if tok.text == "FUN":
            return self.parse_fun()
        if tok.text == "FORALL":
            return self.parse_forall()
        if tok.text == "LET":
            return self.parse_let()
        if tok.text == "MATCH":
            return self.parse_match()
        if tok.text == "REC":
            return self.parse_rec()
        return self.parse_arrow()

    def parse_fun(self) -> Lam:
        start = self.lx.expect("FUN")
        name, dom = self.parse_binder()
        self.lx.expect("=>")
        body = self.parse_term()
        return Lam(name, dom, body, start.line)

    def parse_forall(self) -> Pi:
        start = self.lx.expect("FORALL")
        name, dom = self.parse_binder()
        self.lx.expect(",")
        cod = self.parse_term()
        return Pi(name, dom, cod, start.line)

    def parse_binder(self) -> tuple[str, Term]:
        self.lx.expect("(")
        tok = self.lx.peek()
        if tok is None:
            raise ProofError(self.lx.line, "unfinished binder")
        if tok.kind == "ident" and self._lookahead_is_colon():
            if self.level == 0:
                raise ProofError(tok.line, "`# LEVEL` 0 writes `#N`. Write `FUN (Nat) => #0`, not `FUN (n : Nat) => n`.")
            name = self.lx.expect_ident()
            self.lx.expect(":")
            ty = self.parse_term()
            self.lx.expect(")")
            self._check_binder_name(name.text, name.line)
            return name.text, ty
        ty = self.parse_term()
        self.lx.expect(")")
        if self.level != 0:
            raise ProofError(tok.line, "write a binder as `(name : Ty)`. `# LEVEL` 0 writes `(Ty)`, with no name.")
        return "_", ty

    def _check_binder_name(self, name: str, line: int) -> None:
        if name == "_":
            return
        if name in KEYWORDS:
            raise ProofError(line, f"`{name}` is a keyword and cannot be a variable name")

    def parse_let(self) -> Let:
        start = self.lx.expect("LET")
        if self.level != 2:
            raise ProofError(start.line, "`LET` is `# LEVEL` 2 syntax. That pass turns it into `(FUN (x : Ty) => body) value`.")
        self.lx.expect("(")
        name = self.lx.expect_ident()
        self._check_binder_name(name.text, name.line)
        self.lx.expect(":")
        ty = self.parse_term()
        self.lx.expect(")")
        self.lx.expect(":=")
        value = self.parse_term()
        self.lx.expect("IN")
        body = self.parse_term()
        return Let(name.text, ty, value, body, start.line)

    def parse_match(self) -> Match:
        start = self.lx.expect("MATCH")
        if self.level != 2:
            raise ProofError(start.line, "`MATCH` is level 2 syntax. Level 1 writes the same step as `REC ... END`.")
        target = self.parse_term()
        self.lx.expect("RETURN")
        motive = self.parse_term()
        self.lx.expect("WITH")
        branches: list[Branch] = []
        if not self.lx.at("kw", "|") and not (self.lx.peek() and self.lx.peek().text == "|"):
            raise ProofError(start.line, "a match needs at least one `| ctor =>` branch")
        while self.lx.accept("|"):
            ctor = self.lx.expect_ident()
            arg_names: list[str] = []
            ih_names: list[str] = []
            while self.lx.peek() and self.lx.peek().kind == "ident":
                arg_names.append(self.lx.expect_ident().text)
            if self.lx.accept("WITH"):
                if not (self.lx.peek() and self.lx.peek().kind == "ident"):
                    raise ProofError(ctor.line, "`WITH` must be followed by the recursive-result names")
                while self.lx.peek() and self.lx.peek().kind == "ident":
                    ih_names.append(self.lx.expect_ident().text)
            self.lx.expect("=>")
            body = self.parse_term()
            for nm in arg_names + ih_names:
                if nm in KEYWORDS:
                    raise ProofError(ctor.line, f"`{nm}` is a keyword and cannot be a branch name")
            branches.append(Branch(ctor.text, arg_names, ih_names, body, ctor.line))
        self.lx.expect("END")
        return Match(target, motive, branches, start.line)

    def parse_rec(self) -> Rec:
        start = self.lx.expect("REC")
        ind = self.lx.expect_ident()
        self.lx.expect("MOTIVE")
        self.lx.expect(":")
        motive = self.parse_term()
        methods: list[RecMethod] = []
        while self.lx.accept("METHOD"):
            ctor = self.lx.expect_ident()
            self.lx.expect(":")
            body = self.parse_term()
            methods.append(RecMethod(ctor.text, body, ctor.line))
        self.lx.expect("TARGET")
        self.lx.expect(":")
        target = self.parse_term()
        self.lx.expect("END")
        return Rec(ind.text, motive, methods, target, start.line)

    def parse_arrow(self) -> Term:
        left = self.parse_app()
        if self.lx.accept("->"):
            right = self.parse_term()
            return Pi("_", left, right, term_line(left))
        return left

    def parse_app(self) -> Term:
        fn = self.parse_atom()
        while can_start_atom(self.lx.peek()):
            arg = self.parse_atom()
            fn = App(fn, arg, term_line(fn))
        return fn

    def parse_atom(self) -> Term:
        tok = self.lx.peek()
        if tok is None:
            raise ProofError(self.lx.line, "expected a term")
        if tok.text == "Prop":
            self.lx.pos += 1
            return PROP(tok.line)
        if tok.text == "Type":
            self.lx.pos += 1
            num = self.lx.peek()
            if num is None or num.kind != "number":
                raise ProofError(tok.line, "write `Type` with a universe level, for example `Type 0`")
            self.lx.pos += 1
            universe_level = int(num.text)
            if universe_level > self.universes:
                raise ProofError(
                    tok.line,
                    f"`Type {universe_level}` is above this file's `# UNIVERSES {self.universes}`. "
                    f"Raise `# UNIVERSES` if you really need that universe level.",
                )
            return TYPE(universe_level, tok.line)
        if tok.text == "(":
            self.lx.pos += 1
            term = self.parse_term()
            self.lx.expect(")")
            return term
        if tok.kind == "bvar":
            if self.level != 0:
                raise ProofError(tok.line, "`#0`, `#1`, ... are `# LEVEL` 0 syntax. Use a name here.")
            self.lx.pos += 1
            return BVar(int(tok.text[1:]), tok.line)
        if tok.kind == "ident":
            check_written_name(tok.text, tok.line)
            self.lx.pos += 1
            return RawVar(tok.text, tok.line)
        if tok.text in {"FUN", "FORALL", "LET", "MATCH", "REC"}:
            raise ProofError(
                tok.line,
                f"put parentheses around `{tok.text}` when you pass it as an argument",
            )
        raise ProofError(tok.line, f"expected a term, found `{tok.text}`")


# ---------------------------------------------------------------------------
# Pretty printer
#
# `style` is "named" or "debruijn". "debruijn" prints `#N`.
# `names[0]` is the nearest binder, matching the context convention.
# ---------------------------------------------------------------------------

PREC_LAM = 0
PREC_PI = 1
PREC_APP = 2
PREC_ATOM = 3


def fmt(term: Term, style: str, names: list[str], prec: int = PREC_LAM) -> str:
    text = _fmt(term, style, names)
    # `_fmt` returns (string, precedence) via a pair encoded as tuple.
    rendered, got = text
    if got < prec:
        return f"({rendered})"
    return rendered


def _fmt(term: Term, style: str, names: list[str]) -> tuple[str, int]:
    if isinstance(term, Sort):
        if term.is_prop:
            return "Prop", PREC_ATOM
        return f"Type {term.universe_level}", PREC_ATOM
    if isinstance(term, BVar):
        if style == "named" and term.index < len(names) and names[term.index] != "_":
            return names[term.index], PREC_ATOM
        return f"#{term.index}", PREC_ATOM
    if isinstance(term, RawVar):
        return term.name, PREC_ATOM
    if isinstance(term, Const):
        return term.name, PREC_ATOM
    if isinstance(term, Pi):
        return _fmt_pi(term, style, names), PREC_PI
    if isinstance(term, Lam):
        dom = fmt(term.dom, style, names, PREC_LAM)
        binder_name = term.name if style == "named" else "_"
        shown = [binder_name] + names
        body = fmt(term.body, style, shown, PREC_LAM)
        if style == "debruijn":
            return f"FUN ({dom}) => {body}", PREC_LAM
        return f"FUN ({term.name} : {dom}) => {body}", PREC_LAM
    if isinstance(term, App):
        fn, args = spine(term)
        parts = [fmt(fn, style, names, PREC_APP)]
        for arg in args:
            parts.append(fmt(arg, style, names, PREC_ATOM))
        return " ".join(parts), PREC_APP
    if isinstance(term, Let):
        ty = fmt(term.ty, style, names, PREC_LAM)
        value = fmt(term.value, style, names, PREC_LAM)
        body = fmt(term.body, style, [term.name] + names, PREC_LAM)
        return f"LET ({term.name} : {ty}) := {value} IN {body}", PREC_LAM
    if isinstance(term, Match):
        return _fmt_match(term, style, names), PREC_LAM
    if isinstance(term, Rec):
        return _fmt_rec(term, style, names), PREC_LAM
    return f"<{type(term).__name__}>", PREC_ATOM


def _fmt_pi(term: Pi, style: str, names: list[str]) -> str:
    arrow = _pi_is_arrow(term)
    # `_` is the printer's name for a binder the text does not mention.
    # Level 0 binders are stored under `_` even when `#0` refers to them,
    # so a used binder still has to be printed with `FORALL`.
    inner_name = "_" if arrow or style == "debruijn" or term.name in ("", "_") else term.name
    dom = fmt(term.dom, style, names, PREC_APP if arrow else PREC_LAM)
    body = fmt(term.cod, style, [inner_name] + names, PREC_PI)
    if arrow:
        return f"{dom} -> {body}"
    if inner_name == "_":
        return f"FORALL ({fmt(term.dom, style, names, PREC_LAM)}), {body}"
    return f"FORALL ({term.name} : {fmt(term.dom, style, names, PREC_LAM)}), {body}"


def _contains_raw(term: Term) -> bool:
    if isinstance(term, RawVar):
        return True
    if isinstance(term, (Sort, BVar, Const)):
        return False
    if isinstance(term, (Pi, Lam)):
        child = term.cod if isinstance(term, Pi) else term.body
        return _contains_raw(term.dom) or _contains_raw(child)
    if isinstance(term, App):
        return _contains_raw(term.fn) or _contains_raw(term.arg)
    if isinstance(term, Let):
        return _contains_raw(term.ty) or _contains_raw(term.value) or _contains_raw(term.body)
    if isinstance(term, Match):
        return _contains_raw(term.target) or _contains_raw(term.motive) or any(_contains_raw(b.body) for b in term.branches)
    if isinstance(term, Rec):
        return _contains_raw(term.motive) or any(_contains_raw(m.body) for m in term.methods) or _contains_raw(term.target)
    return False


def _pi_is_arrow(term: Pi) -> bool:
    """True when printing `->` does not drop a variable the body uses.

    A raw `Pa -> Pa` still contains names, not `#N`. The parser built it
    as an arrow (the binder is `_`), so print it as an arrow. A raw
    `FORALL (Pa : Prop), ...` keeps the name. A resolved term is an arrow
    only when `#0` is not free. Level 0 binders are named `_` even when
    `#0` refers to them, so the name alone is not enough.
    """
    if _contains_raw(term.dom) or _contains_raw(term.cod):
        return term.name in ("", "_")
    return not occurs_free(term.cod, 0)


def _fmt_match(term: Match, style: str, names: list[str]) -> str:
    target = fmt(term.target, style, names, PREC_LAM)
    motive = fmt(term.motive, style, names, PREC_LAM)
    lines = [f"MATCH {target} RETURN {motive} WITH"]
    for br in term.branches:
        args = " ".join(br.arg_names)
        ihs = " ".join(br.ih_names)
        head = br.ctor if not args else f"{br.ctor} {args}"
        if ihs:
            head = f"{head} WITH {ihs}"
        local = list(reversed(br.ih_names)) + list(reversed(br.arg_names)) + names
        # Resolver pushes arg names then ih names, each at the front, so the
        # nearest name is the last ih. `local` above matches that.
        body = fmt(br.body, style, local, PREC_LAM)
        lines.append(f"| {head} => {body}")
    lines.append("END")
    return "\n".join(lines)


def _fmt_rec(term: Rec, style: str, names: list[str]) -> str:
    motive = fmt(term.motive, style, names, PREC_LAM)
    lines = [f"REC {term.ind}", f"MOTIVE: {motive}"]
    for method in term.methods:
        lines.append(f"METHOD {method.ctor}: {fmt(method.body, style, names, PREC_LAM)}")
    lines.append(f"TARGET: {fmt(term.target, style, names, PREC_LAM)}")
    lines.append("END")
    return "\n".join(lines)


def fmt_closed(term: Term, style: str) -> str:
    return fmt(term, style, [], PREC_LAM)


def _indent_block(text: str, spaces: int = 2) -> str:
    pad = " " * spaces
    return "\n".join(pad + line if line else line for line in text.split("\n"))


def format_program(prog: Program) -> str:
    """Print this pass's proof. Level 0 prints `#N`. Levels 1 and 2 print names."""
    style = "debruijn" if prog.level == 0 else "named"
    out: list[str] = []
    if prog.level == 2:
        out.append("-- Level 2. Names, `LET`, and `MATCH`.")
    elif prog.level == 1:
        out.append("-- Level 1. `LET` is a function application. `MATCH` is `REC`.")
    else:
        out.append("-- Level 0. Local variables are `#N`. This is the level the kernel checks.")
    out.append(f"-- Source: {prog.path}")
    out.append(f"# LEVEL {prog.level}")
    out.append(f"# UNIVERSES {prog.universes}")
    out.append("")
    for decl in prog.decls:
        if isinstance(decl, IndDecl):
            # Parameters are outermost-first. When printing a later parameter's
            # type, earlier parameters are still open, nearest last.
            param_bits = []
            scoped: list[str] = []
            for p in decl.params:
                pty = fmt(p.ty, style, list(reversed(scoped)), PREC_LAM)
                if style == "debruijn":
                    param_bits.append(f"({pty})")
                else:
                    param_bits.append(f"({p.name} : {pty})")
                scoped.append(p.name)
            fam = fmt(decl.family, style, list(reversed(scoped)), PREC_LAM)
            header = f"INDUCTIVE {decl.name}"
            if param_bits:
                header += " " + " ".join(param_bits)
            out.append(f"-- source line {decl.line}")
            out.append(f"{header} : {fam} WHERE")
            ctor_names = list(reversed(scoped))
            for ctor in decl.ctors:
                out.append(f"| {ctor.name} : {fmt(ctor.ty, style, ctor_names, PREC_LAM)}")
            out.append("")
        elif isinstance(decl, DefDecl):
            kw = "THEOREM" if decl.is_theorem else "DEF"
            out.append(f"-- source line {decl.line}")
            out.append(f"{kw} {decl.name} : {fmt(decl.ty, style, [], PREC_LAM)} :=")
            out.append(_indent_block(fmt(decl.body, style, [], PREC_LAM)))
            out.append("")
    return "\n".join(out).rstrip() + "\n"


def _tree(label: str, children: list[list[str]]) -> list[str]:
    """One node, then each child under `|` or a backtick.

    `format_program` and `format_tree` both print every level. This helper
    is drawing, not a type check, so it is not copied per level.
    """
    if not children:
        return [label]
    lines = [label]
    last = len(children) - 1
    for i, child in enumerate(children):
        elbow = "`-- " if i == last else "|-- "
        pad = "    " if i == last else "|   "
        lines.append(elbow + child[0])
        for extra in child[1:]:
            lines.append(pad + extra)
    return lines


def _tree_term(term: Term) -> list[str]:
    """The term as stored. `App` stays nested; `spine` is not used."""
    if isinstance(term, Sort):
        if term.is_prop:
            return ["Sort Prop"]
        return [f"Sort Type {term.universe_level}"]
    if isinstance(term, BVar):
        return [f"BVar #{term.index}"]
    if isinstance(term, Const):
        return [f"Const {term.name}"]
    if isinstance(term, RawVar):
        return [f"RawVar {term.name}"]
    if isinstance(term, Pi):
        return _tree("Pi", [
            [f"name {term.name}"],
            _tree("dom", [_tree_term(term.dom)]),
            _tree("cod", [_tree_term(term.cod)]),
        ])
    if isinstance(term, Lam):
        return _tree("Lam", [
            [f"name {term.name}"],
            _tree("dom", [_tree_term(term.dom)]),
            _tree("body", [_tree_term(term.body)]),
        ])
    if isinstance(term, App):
        return _tree("App", [
            _tree("fn", [_tree_term(term.fn)]),
            _tree("arg", [_tree_term(term.arg)]),
        ])
    if isinstance(term, Let):
        return _tree("Let", [
            [f"name {term.name}"],
            _tree("ty", [_tree_term(term.ty)]),
            _tree("value", [_tree_term(term.value)]),
            _tree("body", [_tree_term(term.body)]),
        ])
    if isinstance(term, Match):
        branches = []
        for br in term.branches:
            kids = [[f"arg {name}"] for name in br.arg_names]
            kids += [[f"ih {name}"] for name in br.ih_names]
            kids.append(_tree("body", [_tree_term(br.body)]))
            branches.append(_tree(f"Branch {br.ctor}", kids))
        return _tree("Match", [
            _tree("target", [_tree_term(term.target)]),
            _tree("motive", [_tree_term(term.motive)]),
            *branches,
        ])
    if isinstance(term, Rec):
        methods = [
            _tree(f"RecMethod {method.ctor}", [_tree("body", [_tree_term(method.body)])])
            for method in term.methods
        ]
        return _tree(f"Rec {term.ind}", [
            _tree("motive", [_tree_term(term.motive)]),
            *methods,
            _tree("target", [_tree_term(term.target)]),
        ])
    return [f"<{type(term).__name__}>"]


def _tree_decl(decl: object) -> list[str]:
    if isinstance(decl, IndDecl):
        kids = []
        for param in decl.params:
            kids.append(_tree(f"Param {param.name}", [_tree("ty", [_tree_term(param.ty)])]))
        kids.append(_tree("family", [_tree_term(decl.family)]))
        for ctor in decl.ctors:
            kids.append(_tree(f"Ctor {ctor.name}", [_tree("ty", [_tree_term(ctor.ty)])]))
        return _tree(f"IndDecl {decl.name}", kids)
    if isinstance(decl, DefDecl):
        kind = "Theorem" if decl.is_theorem else "Def"
        return _tree(f"{kind} {decl.name}", [
            _tree("ty", [_tree_term(decl.ty)]),
            _tree("body", [_tree_term(decl.body)]),
        ])
    return [f"<{type(decl).__name__}>"]


def format_tree(prog: Program) -> str:
    """Print this pass's proof as a tree. Every level uses this function.

    The `.txt` dump is the proof the next pass reads. This picture is not
    a proof. `App` is the binary node the parser built.
    """
    lines = ["-- Tree view of this level. Not a proof file."]
    if prog.level == 0:
        lines.append("-- A `name` on `Pi` or `Lam` is a label. The kernel reads `BVar`.")
    lines.append("")
    body = _tree("Program", [
        [f"level {prog.level}"],
        [f"universes {prog.universes}"],
        *[_tree_decl(decl) for decl in prog.decls],
    ])
    return "\n".join(lines + body) + "\n"


# ---------------------------------------------------------------------------
# Name resolution
# ---------------------------------------------------------------------------

@dataclass
class CtorInfo:
    name: str
    ind: str
    ty: Term  # closed: parameters quantified on the outside
    line: int


@dataclass
class IndInfo:
    name: str
    nparams: int
    nindices: int
    formation: Term
    sort: Sort
    ctors: list[CtorInfo]
    line: int

    @property
    def empty_elim(self) -> bool:
        """Prop with no constructors. Eliminating it cannot leak a proof."""
        return self.sort.is_prop and len(self.ctors) == 0


@dataclass
class DefInfo:
    name: str
    ty: Term
    value: Term
    is_theorem: bool
    line: int


@dataclass
class Env:
    inds: dict[str, IndInfo] = field(default_factory=dict)
    ctors: dict[str, CtorInfo] = field(default_factory=dict)
    defs: dict[str, DefInfo] = field(default_factory=dict)

    def known(self) -> set[str]:
        return set(self.inds) | set(self.ctors) | set(self.defs)


# ---------------------------------------------------------------------------
# Name walks. One copy per pass. Keep the three in sync.
#
# Level 2 uses `resolve_level2` while asking a match question.
# Level 1 uses `resolve_level1` to turn the whole proof into `#N`.
# Level 0 uses `resolve_level0` to link a global name to a `Const`.
# The `LET` / `MATCH` error text differs on purpose.
# ---------------------------------------------------------------------------

def resolve_level2(term: Term, locals_: list[str], env: Env, extra: set[str] | None = None) -> Term:
    """Level 2. Turn names into `#N` for one match question.

    `ElabAsk` answers what type the target has. This walk builds that
    question. It does not accept the proof. `locals_[0]` is the nearest
    name. Reusing a real name is an error. Copy of `resolve_level1` and
    `resolve_level0`. Keep the three walks in sync.
    """
    globals_ = env.known() | (extra or set())

    def go(t: Term, locs: list[str]) -> Term:
        if isinstance(t, RawVar):
            if t.name == "_":
                raise ProofError(t.line, "`_` is a binder you cannot mention. Give it a name if you use it.")
            if t.name in locs:
                return BVar(locs.index(t.name), t.line)
            if t.name in globals_:
                return Const(t.name, t.line)
            raise ProofError(t.line, f"unknown name `{t.name}`. Define it before you use it.")
        if isinstance(t, (Sort, BVar, Const)):
            return t
        if isinstance(t, Pi):
            _bind_ok_level2(t.name, locs, globals_, t.line)
            return Pi(t.name, go(t.dom, locs), go(t.cod, [t.name] + locs), t.line)
        if isinstance(t, Lam):
            _bind_ok_level2(t.name, locs, globals_, t.line)
            return Lam(t.name, go(t.dom, locs), go(t.body, [t.name] + locs), t.line)
        if isinstance(t, App):
            return App(go(t.fn, locs), go(t.arg, locs), t.line)
        if isinstance(t, (Let, Match)):
            raise ProofError(
                term_line(t),
                "internal: `LET` or `MATCH` reached level 2's name walk. "
                "Elaborate those forms before asking for a type.",
            )
        if isinstance(t, Rec):
            return Rec(
                t.ind,
                go(t.motive, locs),
                [RecMethod(m.ctor, go(m.body, locs), m.line) for m in t.methods],
                go(t.target, locs),
                t.line,
            )
        raise ProofError(term_line(t), f"internal: cannot resolve {type(t).__name__}")

    return go(term, locals_)


def resolve_level1(term: Term, locals_: list[str], env: Env, extra: set[str] | None = None) -> Term:
    """Level 1. Turn every local name in the proof into a `#N`.

    Unknown names and repeated names fail here. Copy of `resolve_level2`
    and `resolve_level0`. Keep the three walks in sync.
    """
    globals_ = env.known() | (extra or set())

    def go(t: Term, locs: list[str]) -> Term:
        if isinstance(t, RawVar):
            if t.name == "_":
                raise ProofError(t.line, "`_` is a binder you cannot mention. Give it a name if you use it.")
            if t.name in locs:
                return BVar(locs.index(t.name), t.line)
            if t.name in globals_:
                return Const(t.name, t.line)
            raise ProofError(t.line, f"unknown name `{t.name}`. Define it before you use it.")
        if isinstance(t, (Sort, BVar, Const)):
            return t
        if isinstance(t, Pi):
            _bind_ok_level1(t.name, locs, globals_, t.line)
            return Pi(t.name, go(t.dom, locs), go(t.cod, [t.name] + locs), t.line)
        if isinstance(t, Lam):
            _bind_ok_level1(t.name, locs, globals_, t.line)
            return Lam(t.name, go(t.dom, locs), go(t.body, [t.name] + locs), t.line)
        if isinstance(t, App):
            return App(go(t.fn, locs), go(t.arg, locs), t.line)
        if isinstance(t, (Let, Match)):
            raise ProofError(
                term_line(t),
                "`LET` and `MATCH` are level 2 syntax. "
                "Level 1 should already have turned `LET` into a function application and `MATCH` into `REC`.",
            )
        if isinstance(t, Rec):
            return Rec(
                t.ind,
                go(t.motive, locs),
                [RecMethod(m.ctor, go(m.body, locs), m.line) for m in t.methods],
                go(t.target, locs),
                t.line,
            )
        raise ProofError(term_line(t), f"internal: cannot resolve {type(t).__name__}")

    return go(term, locals_)


def resolve_level0(term: Term, locals_: list[str], env: Env, extra: set[str] | None = None) -> Term:
    """Level 0. Link a global name (`Nat`, `zero`, `add`) to a `Const`.

    Locals are already `#N` when the kernel runs. A name here is a
    definition, a constructor, or an inductive. `locals_[0]` is the
    nearest binder, used while walking under parameters. Copy of
    `resolve_level1` and `resolve_level2`. Keep the three walks in sync.
    """
    globals_ = env.known() | (extra or set())

    def go(t: Term, locs: list[str]) -> Term:
        if isinstance(t, RawVar):
            if t.name == "_":
                raise ProofError(t.line, "`_` is a binder you cannot mention. Give it a name if you use it.")
            if t.name in locs:
                return BVar(locs.index(t.name), t.line)
            if t.name in globals_:
                return Const(t.name, t.line)
            raise ProofError(t.line, f"unknown name `{t.name}`. Define it before you use it.")
        if isinstance(t, (Sort, BVar, Const)):
            return t
        if isinstance(t, Pi):
            _bind_ok_level0(t.name, locs, globals_, t.line)
            return Pi(t.name, go(t.dom, locs), go(t.cod, [t.name] + locs), t.line)
        if isinstance(t, Lam):
            _bind_ok_level0(t.name, locs, globals_, t.line)
            return Lam(t.name, go(t.dom, locs), go(t.body, [t.name] + locs), t.line)
        if isinstance(t, App):
            return App(go(t.fn, locs), go(t.arg, locs), t.line)
        if isinstance(t, (Let, Match)):
            raise ProofError(
                term_line(t),
                "internal: `LET` or `MATCH` reached the level-0 kernel. "
                "Level 2 should have removed them.",
            )
        if isinstance(t, Rec):
            return Rec(
                t.ind,
                go(t.motive, locs),
                [RecMethod(m.ctor, go(m.body, locs), m.line) for m in t.methods],
                go(t.target, locs),
                t.line,
            )
        raise ProofError(term_line(t), f"internal: cannot resolve {type(t).__name__}")

    return go(term, locals_)


def _bind_ok_level2(name: str, locs: list[str], globals_: set[str], line: int) -> None:
    """Reject a repeated binder name. Copy of `_bind_ok_level1` and `_bind_ok_level0`. Keep the three in sync."""
    if name == "_":
        return
    if name in locs:
        raise ProofError(line, f"`{name}` is already used in an outer binder. Pick another name.")
    if name in globals_:
        raise ProofError(line, f"`{name}` is already declared. Pick another name.")


def _bind_ok_level1(name: str, locs: list[str], globals_: set[str], line: int) -> None:
    """Reject a repeated binder name. Copy of `_bind_ok_level2` and `_bind_ok_level0`. Keep the three in sync."""
    if name == "_":
        return
    if name in locs:
        raise ProofError(line, f"`{name}` is already used in an outer binder. Pick another name.")
    if name in globals_:
        raise ProofError(line, f"`{name}` is already declared. Pick another name.")


def _bind_ok_level0(name: str, locs: list[str], globals_: set[str], line: int) -> None:
    """Reject a repeated binder name. Copy of `_bind_ok_level2` and `_bind_ok_level1`. Keep the three in sync."""
    if name == "_":
        return
    if name in locs:
        raise ProofError(line, f"`{name}` is already used in an outer binder. Pick another name.")
    if name in globals_:
        raise ProofError(line, f"`{name}` is already declared. Pick another name.")


# ---------------------------------------------------------------------------
# Level 0. `Kernel` accepts or rejects the proof.
# ---------------------------------------------------------------------------

class Kernel:
    """Level 0. The only class that accepts or rejects a proof.

    `ElabAsk` is a copy of these methods. Level 2 uses that copy while
    elaborating `MATCH`. Keep the two classes in sync. This class has no
    `lazy` table and no `remember_def`: a definition is checked here,
    not stored for a later question.
    """

    def __init__(self, universes: int):
        self.universes = universes
        self.env = Env()
        self.budget = Budget()
        self.because: list[str] = []

    def fail(self, line: int, message: str) -> None:
        raise ProofError(line, message, list(self.because))

    def note(self, text: str):
        self.because.append(text)
        return _Note(self, text)

    # -- context ----------------------------------------------------------
    # ctx[0] is the nearest binder.
    # The stored type is valid *outside* that binder.
    # lookup shifts it by i+1 so it is valid in the whole context.
    # For `FUN (p : Pa) => p` with Pa : Prop, the inner variable's stored
    # type is `#0` (meaning Pa). lookup shifts it to `#1`, which is Pa
    # once p itself occupies `#0`.

    def lookup(self, n: int, ctx: list[tuple[str, Term]], line: int) -> Term:
        """`n` is a `#N`. It is not an inductive index."""
        if n >= len(ctx):
            self.fail(line, f"`#{n}` does not refer to a binder. Only {len(ctx)} binder(s) are open.")
        _name, ty = ctx[n]
        return shift(ty, n + 1)

    def names(self, ctx: list[tuple[str, Term]]) -> list[str]:
        return [name for name, _ in ctx]

    def show(self, term: Term, ctx: list[tuple[str, Term]]) -> str:
        text = fmt(term, "named", self.names(ctx), PREC_LAM)
        if len(text) > 240:
            return text[:240] + " ..."
        return text

    # -- weak head reduction ----------------------------------------------
    #
    # Reduce a term only far enough to see its outer shape: a function,
    # a constructor, or an application that is stuck. Do not look inside
    # arguments or under binders. That shape is the weak head normal form.
    # It is enough to decide whether two terms compute to the same thing.

    def whnf(self, term: Term) -> Term:
        self.budget.tick(term_line(term))
        if isinstance(term, App):
            fn = self.whnf(term.fn)
            if isinstance(fn, Lam):
                return self.whnf(subst(fn.body, term.arg))
            if fn is term.fn:
                return term
            return App(fn, term.arg, term.line)
        if isinstance(term, Const):
            info = self.env.defs.get(term.name)
            if info is not None:
                return self.whnf(info.value)
            return term
        if isinstance(term, Rec):
            return self._whnf_rec(term)
        return term

    def _whnf_rec(self, rec: Rec) -> Term:
        """Iota: `REC` on a constructor becomes that constructor's method.

        `add n zero` is a recursor aimed at `zero`, so it becomes the zero
        method, which is `n`. `add n (succ k)` becomes the succ method applied
        to `k` and to `add n k`. This is the computation rule Paulin-Mohring
        added when inductive types were added to the Calculus of Constructions.
        https://coq.inria.fr/doc/master/refman/language/core/inductive.html
        """
        self.budget.tick(rec.line)
        target = self.whnf(rec.target)
        head, args = spine(target)
        ctor = self.env.ctors.get(head.name) if isinstance(head, Const) else None
        ind = self.env.inds.get(rec.ind)
        if ctor is None or ind is None or ctor.ind != rec.ind:
            if target is rec.target:
                return rec
            return Rec(rec.ind, rec.motive, rec.methods, target, rec.line)
        if len(args) != ind.nparams + self._ctor_proper_arity(ctor, ind):
            return Rec(rec.ind, rec.motive, rec.methods, target, rec.line)
        param_vals = args[: ind.nparams]
        proper = args[ind.nparams :]
        method = next((m for m in rec.methods if m.ctor == ctor.name), None)
        if method is None:
            return Rec(rec.ind, rec.motive, rec.methods, target, rec.line)
        reduct: Term = method.body
        for arg in proper:
            reduct = App(reduct, arg, rec.line)
        for ih in self.iota_ihs(ind, ctor, rec, param_vals, proper):
            reduct = App(reduct, ih, rec.line)
        return self.whnf(reduct)

    def _ctor_proper_arity(self, ctor: CtorInfo, ind: IndInfo) -> int:
        ty = ctor.ty
        for _ in range(ind.nparams):
            ty = self.whnf(ty)
            if not isinstance(ty, Pi):
                return 0
            ty = ty.cod
        count = 0
        while isinstance(self.whnf(ty), Pi):
            count += 1
            ty = self.whnf(ty).cod
        return count

    def iota_ihs(self, ind: IndInfo, ctor: CtorInfo, rec: Rec, param_vals: list[Term], proper: list[Term]) -> list[Term]:
        """One recursive result per recursive constructor argument.

        For `succ k` the method receives `k` and the result of recurring on `k`.
        """
        ihs: list[Term] = []
        ty = self._instantiate_params(ctor.ty, param_vals)
        depth = 0
        while isinstance(self.whnf(ty), Pi):
            dom = self.whnf(ty).dom
            if self.match_family(dom, ind, param_vals, depth) is not None:
                # The recursive argument is `proper[depth]`, shifted out of
                # the telescope. It is a term in the outer context.
                sub = proper[depth]
                ihs.append(Rec(rec.ind, rec.motive, rec.methods, sub, rec.line))
            ty = self.whnf(ty).cod
            depth += 1
        return ihs

    # -- conversion -------------------------------------------------------
    #
    # Two types are convertible when reduction makes them the same tree.
    # That is the equality used when a proof's computed type is compared
    # with the type you wrote. It is not a type you can mention in a proof.
    # The equality you can mention is the inductive `Id`.

    def conv(self, a: Term, b: Term, ctx: list[tuple[str, Term]], line: int) -> None:
        self.budget.tick(line)
        a_n = self.whnf(a)
        b_n = self.whnf(b)
        if isinstance(a_n, Lam) and not isinstance(b_n, Lam):
            # Eta: `\x => f x` matches `f` when x is fresh. Binder types are
            # compared when both sides are lambdas (below).
            self.conv(a_n.body, App(shift(b_n, 1), BVar(0), line), _push(ctx, a_n.name, a_n.dom), line)
            return
        if isinstance(b_n, Lam) and not isinstance(a_n, Lam):
            self.conv(b_n.body, App(shift(a_n, 1), BVar(0), line), _push(ctx, b_n.name, b_n.dom), line)
            return
        if type(a_n) is not type(b_n):
            self._conv_fail(a, b, ctx, line)
        if isinstance(a_n, Sort):
            if a_n != b_n:
                if not a_n.is_prop and not b_n.is_prop:
                    self.fail(
                        line,
                        f"`Type {a_n.universe_level}` and `Type {b_n.universe_level}` are different. "
                        "This checker has no cumulativity, so a term of one `Type` is not "
                        "a term of a higher `Type`. Write the `Type` you mean.",
                    )
                self._conv_fail(a, b, ctx, line)
            return
        if isinstance(a_n, BVar):
            if a_n.index != b_n.index:
                self._conv_fail(a, b, ctx, line)
            return
        if isinstance(a_n, Const):
            if a_n.name != b_n.name:
                self._conv_fail(a, b, ctx, line)
            return
        if isinstance(a_n, Pi):
            assert isinstance(b_n, Pi)
            self.conv(a_n.dom, b_n.dom, ctx, line)
            self.conv(a_n.cod, b_n.cod, _push(ctx, a_n.name, a_n.dom), line)
            return
        if isinstance(a_n, Lam):
            assert isinstance(b_n, Lam)
            self.conv(a_n.dom, b_n.dom, ctx, line)
            self.conv(a_n.body, b_n.body, _push(ctx, a_n.name, a_n.dom), line)
            return
        if isinstance(a_n, App):
            assert isinstance(b_n, App)
            self.conv(a_n.fn, b_n.fn, ctx, line)
            self.conv(a_n.arg, b_n.arg, ctx, line)
            return
        if isinstance(a_n, Rec):
            assert isinstance(b_n, Rec)
            if a_n.ind != b_n.ind or len(a_n.methods) != len(b_n.methods):
                self._conv_fail(a, b, ctx, line)
            self.conv(a_n.motive, b_n.motive, ctx, line)
            for m1, m2 in zip(a_n.methods, b_n.methods):
                if m1.ctor != m2.ctor:
                    self._conv_fail(a, b, ctx, line)
                self.conv(m1.body, m2.body, ctx, line)
            self.conv(a_n.target, b_n.target, ctx, line)
            return
        self._conv_fail(a, b, ctx, line)

    def _conv_fail(self, a: Term, b: Term, ctx: list[tuple[str, Term]], line: int) -> None:
        self.fail(
            line,
            "these two terms are not equal, even after computing. "
            f"One side is `{self.show(a, ctx)}`. The other is `{self.show(b, ctx)}`.",
        )

    # -- inference --------------------------------------------------------

    def infer(self, term: Term, ctx: list[tuple[str, Term]]) -> tuple[Term, Term]:
        """Return (checked term, its type). Locals are already `#N`."""
        if isinstance(term, Sort):
            if term.is_prop:
                return term, TYPE(0, term.line)
            return term, TYPE(term.universe_level + 1, term.line)
        if isinstance(term, BVar):
            return term, self.lookup(term.index, ctx, term.line)
        if isinstance(term, Const):
            if term.name in self.env.defs:
                return term, self.env.defs[term.name].ty
            if term.name in self.env.ctors:
                return term, self.env.ctors[term.name].ty
            if term.name in self.env.inds:
                return term, self.env.inds[term.name].formation
            self.fail(term.line, f"unknown name `{term.name}`")
        if isinstance(term, Pi):
            dom_e, s1 = self._as_sort(term.dom, ctx, "the input of a function")
            require_role(self, term.name, isinstance(self.whnf(dom_e), Sort), term.line, self.show(dom_e, ctx))
            cod_e, s2 = self._as_sort(term.cod, _push(ctx, term.name, dom_e), "the output of a function")
            return Pi(term.name, dom_e, cod_e, term.line), self.sort_of_pi(s1, s2, term.line)
        if isinstance(term, Lam):
            dom_e, s1 = self._as_sort(term.dom, ctx, "the type written on a function")
            require_role(self, term.name, isinstance(self.whnf(dom_e), Sort), term.line, self.show(dom_e, ctx))
            body_e, body_ty = self.infer(term.body, _push(ctx, term.name, dom_e))
            return Lam(term.name, dom_e, body_e, term.line), Pi(term.name, dom_e, body_ty, term.line)
        if isinstance(term, App):
            fn_e, fn_ty = self.infer(term.fn, ctx)
            fn_ty_n = self.whnf(fn_ty)
            if not isinstance(fn_ty_n, Pi):
                self.fail(
                    term.line,
                    f"this is applied to an argument, but its type is `{self.show(fn_ty, ctx)}`, "
                    "which is not a function. A function type looks like `Ty -> Uy` or `FORALL (x : Ty), Uy`.",
                )
            arg_e = self.check(term.arg, fn_ty_n.dom, ctx)
            return App(fn_e, arg_e, term.line), subst(fn_ty_n.cod, arg_e)
        if isinstance(term, (Let, Match)):
            self.fail(
                term_line(term),
                "internal: `LET` and `MATCH` reached the kernel. "
                "Level 2 should have removed them before this pass.",
            )
        if isinstance(term, Rec):
            return self._infer_rec(term, ctx)
        if isinstance(term, RawVar):
            self.fail(term.line, f"internal: `{term.name}` was not resolved")
        self.fail(term_line(term), f"internal: cannot infer {type(term).__name__}")
        raise AssertionError

    def check(self, term: Term, expected: Term, ctx: list[tuple[str, Term]]) -> Term:
        expected_n = self.whnf(expected)
        if isinstance(term, Lam) and isinstance(expected_n, Pi):
            dom_e, _ = self._as_sort(term.dom, ctx, "the type written on a function")
            require_role(self, term.name, isinstance(self.whnf(dom_e), Sort), term.line, self.show(dom_e, ctx))
            self.conv(dom_e, expected_n.dom, ctx, term.line)
            body_e = self.check(term.body, expected_n.cod, _push(ctx, term.name, expected_n.dom))
            return Lam(term.name, dom_e, body_e, term.line)
        elaborated, got = self.infer(term, ctx)
        self.conv(got, expected, ctx, term.line)
        return elaborated

    def _as_sort(self, term: Term, ctx: list[tuple[str, Term]], what: str) -> tuple[Term, Sort]:
        elaborated, ty = self.infer(term, ctx)
        ty_n = self.whnf(ty)
        if not isinstance(ty_n, Sort):
            self.fail(
                term_line(term),
                f"{what} must be a type. A type has a sort, `Prop` or `Type n`. "
                f"This term has type `{self.show(ty, ctx)}`.",
            )
        return elaborated, ty_n

    def sort_of_pi(self, s1: Sort, s2: Sort, line: int) -> Sort:
        """Which sort a function type lives in.

        If the output is a Prop, the whole function is a Prop. The input may
        be a `Type`. That is impredicativity, and it is limited to Prop.

        If the output is a `Type`, the function lives at the max of the two
        universe levels. An input of Prop does not raise the universe level.
        Doing the Prop rule for `Type` as well would be Girard's paradox:
        one impredicative `Type` can prove False.

        https://en.wikipedia.org/wiki/Girard%27s_paradox
        """
        if s2.is_prop:
            return PROP(line)
        if s1.is_prop:
            return TYPE(s2.universe_level, line)
        return TYPE(max(s1.universe_level, s2.universe_level), line)

    # -- inductives -------------------------------------------------------

    def add_inductive(self, decl: IndDecl, verify: bool = True) -> None:
        if decl.name in self.env.known():
            self.fail(decl.line, f"`{decl.name}` is already defined")
        if not is_type_name(decl.name):
            self.fail(
                decl.line,
                f"`{decl.name}` is an inductive, so it is a type. "
                "Write at least two characters: one leading capital and then lowercase, as in `Nat`.",
            )
        params: list[Param] = []
        locs: list[str] = []
        for p in decl.params:
            ty = resolve_level0(p.ty, locs, self.env)
            # `verify` is false only while level 2 is asking what a match
            # eliminates. Positivity and the other kernel checks run later,
            # in `check_program`, on the level-0 proof.
            if verify:
                self._as_sort(ty, _param_ctx(params), f"parameter `{p.name}`")
            require_role(self, p.name, isinstance(self.whnf(ty), Sort), p.line, self.show(ty, []))
            # Context for the next parameter: this parameter is now nearest,
            # and its stored type is valid outside it, which is `ty` as just checked.
            params.append(Param(p.name, ty, p.line))
            locs = [p.name] + locs
        # `params[0]` is the outermost parameter. The context stores the
        # nearest parameter at `#0`, which is what `#N` expects.
        ctx = _param_ctx(params)
        # params[0] is outermost, but resolve wants the nearest name first.
        family = resolve_level0(decl.family, [p.name for p in reversed(params)], self.env)
        if verify:
            self._check_family(family, ctx, decl.line)
        formation = family
        for p in reversed(params):
            formation = Pi(p.name, p.ty, formation, decl.line)
        sort = self._final_sort(formation, decl.line)
        nindices = self._count_indices(formation, len(params))
        info = IndInfo(decl.name, len(params), nindices, formation, sort, [], decl.line)
        # Constructors mention the type being defined (`succ : Nat -> Nat`).
        # Put it in the environment before checking those types.
        self.env.inds[decl.name] = info
        extra = {decl.name}
        resolved_ctors: list[CtorDecl] = []
        ctor_infos: list[CtorInfo] = []
        param_names = [p.name for p in reversed(params)]
        for ctor in decl.ctors:
            if ctor.name in self.env.known() or ctor.name == decl.name or any(c.name == ctor.name for c in ctor_infos):
                self.fail(ctor.line, f"`{ctor.name}` is already used")
            surface = resolve_level0(ctor.ty, param_names, self.env, extra)
            if verify:
                self._check_constructor(surface, decl.name, len(params), ctx, ctor.line)
            closed = surface
            for p in reversed(params):
                closed = Pi(p.name, p.ty, closed, ctor.line)
            require_role(self, ctor.name, isinstance(self.whnf(closed), Sort), ctor.line, self.show(closed, []))
            ctor_infos.append(CtorInfo(ctor.name, decl.name, closed, ctor.line))
            resolved_ctors.append(CtorDecl(ctor.name, surface, ctor.line))
        info.ctors = ctor_infos
        self.env.inds[decl.name] = info
        for ctor in ctor_infos:
            self.env.ctors[ctor.name] = ctor
        decl.resolved_params = params
        decl.resolved_family = family
        decl.resolved_ctors = resolved_ctors

    def _check_family(self, family: Term, ctx: list[tuple[str, Term]], line: int) -> None:
        """Every index domain is a type, and the final result is Prop or Type n."""
        ty: Term = family
        local = ctx
        while isinstance(ty, Pi):
            dom_e, _ = self._as_sort(ty.dom, local, "an index")
            require_role(self, ty.name, isinstance(self.whnf(dom_e), Sort), ty.line, self.show(dom_e, local))
            # Replace the domain with the elaborated one by walking a copy only
            # for checking; the resolved term is already the user's.
            local = _push(local, ty.name, dom_e)
            ty = ty.cod
        if not isinstance(ty, Sort):
            # It might be a name that reduces to a sort. Infer and require a sort,
            # but the surface form must still be exactly Prop or Type n so the
            # sort does not depend on a parameter or an index.
            self.fail(
                line,
                "the sort at the end of an inductive (after the colon) must be "
                "`Prop` or `Type n`. It cannot be a name or depend on a parameter.",
            )

    def _final_sort(self, formation: Term, line: int) -> Sort:
        ty = formation
        while isinstance(self.whnf(ty), Pi):
            ty = self.whnf(ty).cod
        ty = self.whnf(ty)
        if not isinstance(ty, Sort) or contains_bvar(ty):
            self.fail(line, "the inductive's sort must be Prop or Type n, not a type that depends on its parameters")
        return ty

    def _count_indices(self, formation: Term, nparams: int) -> int:
        ty = formation
        for _ in range(nparams):
            ty = self.whnf(ty).cod
        count = 0
        while isinstance(self.whnf(ty), Pi):
            count += 1
            ty = self.whnf(ty).cod
        return count

    def _check_constructor(self, ty: Term, ind: str, nparams: int, ctx: list[tuple[str, Term]], line: int) -> None:
        """Strict positivity, and the constructor returns this inductive.

        A constructor argument may be the inductive itself (`succ : Nat -> Nat`),
        or a type that does not mention it (`conj : Pa -> Qa -> And Pa Qa`).
        It may not put the inductive to the left of an arrow
        (`bad : (Bad -> Empty) -> Bad`), which is a standard way to encode
        a paradox. This is the restriction called strict positivity.

        https://coq.inria.fr/doc/master/refman/language/core/inductive.html
        """
        local = ctx
        depth = 0
        cursor = ty
        while isinstance(cursor, Pi):
            if not self._strictly_positive(cursor.dom, ind, nparams, depth):
                self.fail(
                    line,
                    f"constructor argument `{self.show(cursor.dom, local)}` is not strictly positive. "
                    f"`{ind}` may occur as an argument (`{ind}` or `{ind} a b`), "
                    "but not inside the input of a function and not inside another argument.",
                )
            dom_e, _ = self._as_sort(cursor.dom, local, "a constructor argument")
            require_role(self, cursor.name, isinstance(self.whnf(dom_e), Sort), cursor.line, self.show(dom_e, local))
            local = _push(local, cursor.name, dom_e)
            cursor = cursor.cod
            depth += 1
        head, args = spine(self.whnf(cursor))
        if not isinstance(head, Const) or head.name != ind:
            self.fail(line, f"a constructor of `{ind}` must end by returning `{ind}`, applied to its parameters and indices")
        if len(args) < nparams:
            self.fail(line, f"the return type of this constructor does not pass all {nparams} parameter(s)")
        for i in range(nparams):
            expect = depth + nparams - 1 - i
            if not isinstance(args[i], BVar) or args[i].index != expect:
                self.fail(
                    line,
                    "parameters are fixed for the whole inductive. "
                    "Pass each parameter unchanged in the constructor's return type.",
                )
        for arg in args[nparams:]:
            if contains_const(arg, ind):
                self.fail(line, f"an index of `{ind}` cannot contain `{ind}` itself")
        # The return type must be well-formed. Infer it in the local context.
        self.infer(cursor, local)

    def _strictly_positive(self, ty: Term, ind: str, nparams: int, depth: int) -> bool:
        if not contains_const(ty, ind):
            return True
        tyn = self.whnf(ty)
        head, args = spine(tyn)
        if isinstance(head, Const) and head.name == ind:
            if len(args) < nparams:
                return False
            for i in range(nparams):
                expect = depth + nparams - 1 - i
                if not isinstance(args[i], BVar) or args[i].index != expect:
                    return False
            return all(not contains_const(a, ind) for a in args)
        if isinstance(tyn, Pi):
            # `Ty -> Ind` would be a functional recursive argument. Reject it
            # so the recursor stays the simple "one result per sub-tree" kind.
            if contains_const(tyn.dom, ind) or contains_const(tyn.cod, ind):
                return False
        return False

    # -- recursors --------------------------------------------------------

    def _infer_rec(self, rec: Rec, ctx: list[tuple[str, Term]]) -> tuple[Term, Term]:
        if rec.ind not in self.env.inds:
            self.fail(rec.line, f"unknown inductive `{rec.ind}`")
        motive_e, motive_ty = self.infer(rec.motive, ctx)
        target_e, target_ty = self.infer(rec.target, ctx)
        ind = self.env.inds[rec.ind]
        param_vals, index_vals = self._split_target(ind, target_ty, rec.line, ctx)
        self._check_motive(ind, motive_ty, param_vals, ctx, term_line(rec.motive))
        if len(rec.methods) != len(ind.ctors):
            self.fail(
                rec.line,
                f"`{ind.name}` has {len(ind.ctors)} constructor(s), so `REC` needs that many `METHOD` lines "
                f"({', '.join(c.name for c in ind.ctors) or 'none'})",
            )
        methods_e: list[RecMethod] = []
        for ctor, method in zip(ind.ctors, rec.methods):
            if method.ctor != ctor.name:
                self.fail(method.line, f"expected `METHOD {ctor.name}:`, found `METHOD {method.ctor}:`. Keep constructor order.")
            expected = self.method_type(ind, ctor, param_vals, motive_e, rec.line)
            body_e = self.check(method.body, expected, ctx)
            methods_e.append(RecMethod(ctor.name, body_e, method.line))
        result_ty = self._result_type(motive_e, index_vals, target_e)
        return Rec(rec.ind, motive_e, methods_e, target_e, rec.line), result_ty

    def _count_recursive(self, ind: IndInfo, ctor: CtorInfo, param_vals: list[Term]) -> int:
        ty = self._instantiate_params(ctor.ty, param_vals)
        count = 0
        depth = 0
        while isinstance(self.whnf(ty), Pi):
            if self.match_family(self.whnf(ty).dom, ind, param_vals, depth) is not None:
                count += 1
            ty = self.whnf(ty).cod
            depth += 1
        return count

    def _split_target(
        self, ind: IndInfo, target_ty: Term, line: int, ctx: list[tuple[str, Term]]
    ) -> tuple[list[Term], list[Term]]:
        head, args = spine(self.whnf(target_ty))
        if not isinstance(head, Const) or head.name != ind.name:
            self.fail(
                line,
                f"the target has type `{self.show(target_ty, ctx)}`, not `{ind.name}`",
            )
        need = ind.nparams + ind.nindices
        if len(args) != need:
            self.fail(
                line,
                f"`{ind.name}` expects {ind.nparams} parameter(s) and {ind.nindices} index(es); "
                f"this application has {len(args)} argument(s)",
            )
        return args[: ind.nparams], args[ind.nparams :]

    def _check_motive(
        self,
        ind: IndInfo,
        motive_ty: Term,
        param_vals: list[Term],
        ctx: list[tuple[str, Term]],
        line: int,
    ) -> None:
        """Motive type: forall indices, Ind params indices -> Sort.

        The sort is what the elimination produces. A Prop inductive that has
        a constructor may only produce a Prop. Otherwise a proof of `And p q`
        could be turned into a number, and the number could depend on which
        proof you had. `Empty` has no proof, so it may produce anything:
        from a contradiction you may conclude any type. Coq calls the larger
        rule singleton elimination; this checker only does the empty case,
        which is the one that is easy to see is safe.
        """
        index_doms, family_sort = self._index_telescope(ind, param_vals)
        ty = motive_ty
        local = ctx
        for i, dom in enumerate(index_doms):
            ty_n = self.whnf(ty)
            if not isinstance(ty_n, Pi):
                self.fail(line, f"the motive of `{ind.name}` must take {ind.nindices} index argument(s) and then the target")
            self.conv(ty_n.dom, dom, local, line)
            local = _push(local, ty_n.name, ty_n.dom)
            ty = ty_n.cod
        ty_n = self.whnf(ty)
        if not isinstance(ty_n, Pi):
            self.fail(line, "the motive must take the target after its indices")
        family = self._family_under_indices(ind, param_vals)
        self.conv(ty_n.dom, family, local, line)
        result_sort_ty = self.whnf(ty_n.cod)
        # The codomain is under one more binder. A bare Sort does not care.
        if not isinstance(result_sort_ty, Sort):
            self.fail(
                line,
                "the motive must return a type in Prop or Type n. "
                f"The checker found `{self.show(result_sort_ty, _push(local, ty_n.name, ty_n.dom))}`.",
            )
        if ind.sort.is_prop and not ind.empty_elim and not result_sort_ty.is_prop:
            self.fail(
                line,
                f"`{ind.name}` lives in Prop and has a constructor, so eliminating it may only "
                "produce a Prop. Producing a Type would let a proof smuggle out a piece of data. "
                "`Empty` is the exception: it has no constructors, so there is nothing to smuggle. "
                "To carry data, put the inductive in Type (this is how `Id` works).",
            )
        # `family_sort` is the inductive's sort. We don't unify it with the
        # motive; the check above is the restriction.
        _ = family_sort

    def _index_telescope(self, ind: IndInfo, param_vals: list[Term]) -> tuple[list[Term], Sort]:
        ty = ind.formation
        for value in param_vals:
            ty = self.whnf(ty)
            if not isinstance(ty, Pi):
                self.fail(ind.line, f"internal: `{ind.name}` ran out of parameters")
            ty = subst(ty.cod, value)
        doms: list[Term] = []
        while True:
            tyn = self.whnf(ty)
            if isinstance(tyn, Sort):
                return doms, tyn
            if not isinstance(tyn, Pi):
                self.fail(ind.line, f"internal: `{ind.name}`'s indices do not end in a sort")
            doms.append(tyn.dom)
            ty = tyn.cod

    def _family_under_indices(self, ind: IndInfo, param_vals: list[Term]) -> Term:
        """`Ind params #indices`, valid under the index binders (not under the value binder)."""
        term: Term = Const(ind.name, ind.line)
        n = ind.nindices
        for value in param_vals:
            term = App(term, shift(value, n), ind.line)
        for k in range(n):
            term = App(term, BVar(n - 1 - k), ind.line)
        return term

    def _result_type(self, motive: Term, index_vals: list[Term], target: Term) -> Term:
        return apply_many(motive, index_vals + [target], term_line(target))

    def method_type(self, ind: IndInfo, ctor: CtorInfo, param_vals: list[Term], motive: Term, line: int) -> Term:
        """The type of one constructor's method.

        Arguments first, in constructor order. Then one recursive result
        per recursive argument. The conclusion is the motive at that constructor.
        """
        ty = self._instantiate_params(ctor.ty, param_vals)
        doms: list[Term] = []
        cursor = ty
        while isinstance(self.whnf(cursor), Pi):
            doms.append(self.whnf(cursor).dom)
            cursor = self.whnf(cursor).cod
        ret = self.whnf(cursor)
        n = len(doms)
        head, ret_args = spine(ret)
        if not isinstance(head, Const) or head.name != ind.name:
            self.fail(line, f"internal: constructor `{ctor.name}` does not return `{ind.name}`")
        indices = ret_args[ind.nparams:]
        conclusion: Term = shift(motive, n)
        for idx in indices:
            conclusion = App(conclusion, idx, line)
        conclusion = App(conclusion, self._ctor_applied(ctor, param_vals, n), line)
        ih_types: list[Term] = []
        for i, dom in enumerate(doms):
            rec_indices = self.match_family(dom, ind, param_vals, i)
            if rec_indices is None:
                continue
            ih: Term = shift(motive, n)
            for idx in rec_indices:
                ih = App(ih, shift(idx, n - i), line)
            ih = App(ih, BVar(n - 1 - i), line)
            ih_types.append(ih)
        result: Term = shift(conclusion, len(ih_types))
        domains = list(doms)
        for j, ih in enumerate(ih_types):
            domains.append(shift(ih, j))
        for dom in reversed(domains):
            result = Pi("_", dom, result, line)
        return result

    def _instantiate_params(self, ty: Term, param_vals: list[Term]) -> Term:
        for value in param_vals:
            ty = self.whnf(ty)
            if not isinstance(ty, Pi):
                raise ProofError(term_line(ty), "internal: constructor has fewer parameters than the inductive")
            ty = subst(ty.cod, value)
        return ty

    def _ctor_applied(self, ctor: CtorInfo, param_vals: list[Term], nproper: int) -> Term:
        term: Term = Const(ctor.name, ctor.line)
        for value in param_vals:
            term = App(term, shift(value, nproper), ctor.line)
        for j in range(nproper):
            term = App(term, BVar(nproper - 1 - j), ctor.line)
        return term

    def match_family(self, ty: Term, ind: IndInfo, param_vals: list[Term], depth: int) -> list[Term] | None:
        """If `ty` is this inductive at the same parameters, return its indices.

        `depth` is how many proper-argument binders we are under.
        Returns None when `ty` is not a recursive call.
        """
        if not contains_const(ty, ind.name):
            return None
        head, args = spine(self.whnf(ty))
        if not isinstance(head, Const) or head.name != ind.name:
            return None
        if len(args) != ind.nparams + ind.nindices:
            return None
        for i, value in enumerate(param_vals):
            # Compare without emitting a failure: inequality just means
            # "not a recursive call on this inductive".
            if not self._try_conv(args[i], shift(value, depth)):
                return None
        return args[ind.nparams:]

    def _try_conv(self, a: Term, b: Term) -> bool:
        snapshot = self.budget.steps
        try:
            self.conv(a, b, [], term_line(a) or term_line(b) or 1)
            return True
        except ProofError:
            self.budget.steps = snapshot
            return False

    def _pi_domains(self, ty: Term) -> list[Term]:
        doms: list[Term] = []
        while isinstance(self.whnf(ty), Pi):
            tyn = self.whnf(ty)
            assert isinstance(tyn, Pi)
            doms.append(tyn.dom)
            ty = tyn.cod
        return doms

    # -- definitions ------------------------------------------------------

    def add_def(self, decl: DefDecl) -> None:
        if decl.name in self.env.known():
            self.fail(decl.line, f"`{decl.name}` is already defined")
        with self.note(f"while checking the type of `{decl.name}`"):
            ty = resolve_level0(decl.ty, [], self.env)
            ty_e, _sort = self._as_sort(ty, [], f"`{decl.name}`'s declared type")
            require_role(self, decl.name, isinstance(self.whnf(ty_e), Sort), decl.line, self.show(ty_e, []))
        with self.note(f"while checking the body of `{decl.name}`"):
            body = resolve_level0(decl.body, [], self.env)
            if contains_const(body, decl.name) or contains_const(ty_e, decl.name):
                self.fail(
                    decl.line,
                    f"`{decl.name}` mentions itself. Definitions are not recursive. "
                    "Walk an inductive with `MATCH` or `REC`; those unfold only on a constructor.",
                )
            body_e = self.check(body, ty_e, [])
        decl.resolved_ty = ty
        decl.elaborated_ty = ty_e
        decl.elaborated_body = body_e
        self.env.defs[decl.name] = DefInfo(decl.name, ty_e, body_e, decl.is_theorem, decl.line)


# `_push` and `_param_ctx` build the context list (nearest binder at `#0`).
# `Kernel` and `ElabAsk` both call them. They do not decide a type, so they
# are not copied. `_Note` is the same kind of helper: both classes use it to
# attach a "while ..." note to an error.

def _push(ctx: list[tuple[str, Term]], name: str, ty: Term) -> list[tuple[str, Term]]:
    return [(name, ty)] + ctx


def _param_ctx(params: list[Param]) -> list[tuple[str, Term]]:
    """Nearest parameter at `#0`. Not an inductive index.

    Each stored type was checked before that parameter was pushed, so it is
    already valid in the context outside its binder. `lookup` does the shift.
    """
    ctx: list[tuple[str, Term]] = []
    for p in params:
        ctx = [(p.name, p.ty)] + ctx
    return ctx


class _Note:
    """Drop a `while ...` note when the `WITH` block ends.

    `Kernel` and `ElabAsk` both use this. It does not decide a type, so it
    is not copied.
    """

    def __init__(self, checker, text: str):
        self.checker = checker
        self.text = text

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc, tb):
        if self.checker.because and self.checker.because[-1] == self.text:
            self.checker.because.pop()
        return False


# ---------------------------------------------------------------------------
# Level 2. `ElabAsk` answers `MATCH` questions. It does not accept a proof.
# Keep it in sync with `Kernel`.
# ---------------------------------------------------------------------------

class ElabAsk:
    """Level 2's copy of the kernel, used to elaborate `MATCH`.

    Level 2 does not accept a proof file. `Elaborator` uses this class to
    learn which inductive the target has and what type each branch
    argument has. The methods are copies of `Kernel`. Keep the two
    classes in sync. Two differences on purpose:

    * calls go to `resolve_level2`, not `resolve_level0`
    * `lazy` / `remember_def` / `force_def` live only here, so a later
      match can ask for a definition level 0 has not checked yet

    `Elaborator` calls `add_inductive` with `verify=False`, plus
    `remember_def`, `infer`, `whnf`, `show`, `fail`, `method_type`,
    `_split_target`, `_pi_domains`, and `_count_recursive`. `elaborate`
    also calls `note`. The other methods are here because those calls
    need them (`infer` calls `check` and `conv`).
    """

    def __init__(self, universes: int):
        self.universes = universes
        self.env = Env()
        self.budget = Budget()
        self.because: list[str] = []
        # Definitions whose bodies are still named. `force_def` resolves
        # one when a later match question needs its type. This does not
        # accept the definition. `Kernel.add_def` does that, at level 0.
        self.lazy: dict[str, DefDecl] = {}

    def fail(self, line: int, message: str) -> None:
        raise ProofError(line, message, list(self.because))

    def note(self, text: str):
        self.because.append(text)
        return _Note(self, text)

    # -- context ----------------------------------------------------------
    # ctx[0] is the nearest binder.
    # The stored type is valid *outside* that binder.
    # lookup shifts it by i+1 so it is valid in the whole context.
    # For `FUN (p : Pa) => p` with Pa : Prop, the inner variable's stored
    # type is `#0` (meaning Pa). lookup shifts it to `#1`, which is Pa
    # once p itself occupies `#0`.

    def lookup(self, n: int, ctx: list[tuple[str, Term]], line: int) -> Term:
        """`n` is a `#N`. It is not an inductive index."""
        if n >= len(ctx):
            self.fail(line, f"`#{n}` does not refer to a binder. Only {len(ctx)} binder(s) are open.")
        _name, ty = ctx[n]
        return shift(ty, n + 1)

    def names(self, ctx: list[tuple[str, Term]]) -> list[str]:
        return [name for name, _ in ctx]

    def show(self, term: Term, ctx: list[tuple[str, Term]]) -> str:
        text = fmt(term, "named", self.names(ctx), PREC_LAM)
        if len(text) > 240:
            return text[:240] + " ..."
        return text

    # -- weak head reduction ----------------------------------------------
    #
    # Reduce a term only far enough to see its outer shape: a function,
    # a constructor, or an application that is stuck. Do not look inside
    # arguments or under binders. That shape is the weak head normal form.
    # It is enough to decide whether two terms compute to the same thing.

    def whnf(self, term: Term) -> Term:
        self.budget.tick(term_line(term))
        if isinstance(term, App):
            fn = self.whnf(term.fn)
            if isinstance(fn, Lam):
                return self.whnf(subst(fn.body, term.arg))
            if fn is term.fn:
                return term
            return App(fn, term.arg, term.line)
        if isinstance(term, Const):
            self.force_def(term.name)
            info = self.env.defs.get(term.name)
            if info is not None:
                return self.whnf(info.value)
            return term
        if isinstance(term, Rec):
            return self._whnf_rec(term)
        return term

    def _whnf_rec(self, rec: Rec) -> Term:
        """Iota: `REC` on a constructor becomes that constructor's method.

        `add n zero` is a recursor aimed at `zero`, so it becomes the zero
        method, which is `n`. `add n (succ k)` becomes the succ method applied
        to `k` and to `add n k`. This is the computation rule Paulin-Mohring
        added when inductive types were added to the Calculus of Constructions.
        https://coq.inria.fr/doc/master/refman/language/core/inductive.html
        """
        self.budget.tick(rec.line)
        target = self.whnf(rec.target)
        head, args = spine(target)
        ctor = self.env.ctors.get(head.name) if isinstance(head, Const) else None
        ind = self.env.inds.get(rec.ind)
        if ctor is None or ind is None or ctor.ind != rec.ind:
            if target is rec.target:
                return rec
            return Rec(rec.ind, rec.motive, rec.methods, target, rec.line)
        if len(args) != ind.nparams + self._ctor_proper_arity(ctor, ind):
            return Rec(rec.ind, rec.motive, rec.methods, target, rec.line)
        param_vals = args[: ind.nparams]
        proper = args[ind.nparams :]
        method = next((m for m in rec.methods if m.ctor == ctor.name), None)
        if method is None:
            return Rec(rec.ind, rec.motive, rec.methods, target, rec.line)
        reduct: Term = method.body
        for arg in proper:
            reduct = App(reduct, arg, rec.line)
        for ih in self.iota_ihs(ind, ctor, rec, param_vals, proper):
            reduct = App(reduct, ih, rec.line)
        return self.whnf(reduct)

    def _ctor_proper_arity(self, ctor: CtorInfo, ind: IndInfo) -> int:
        ty = ctor.ty
        for _ in range(ind.nparams):
            ty = self.whnf(ty)
            if not isinstance(ty, Pi):
                return 0
            ty = ty.cod
        count = 0
        while isinstance(self.whnf(ty), Pi):
            count += 1
            ty = self.whnf(ty).cod
        return count

    def iota_ihs(self, ind: IndInfo, ctor: CtorInfo, rec: Rec, param_vals: list[Term], proper: list[Term]) -> list[Term]:
        """One recursive result per recursive constructor argument.

        For `succ k` the method receives `k` and the result of recurring on `k`.
        """
        ihs: list[Term] = []
        ty = self._instantiate_params(ctor.ty, param_vals)
        depth = 0
        while isinstance(self.whnf(ty), Pi):
            dom = self.whnf(ty).dom
            if self.match_family(dom, ind, param_vals, depth) is not None:
                # The recursive argument is `proper[depth]`, shifted out of
                # the telescope. It is a term in the outer context.
                sub = proper[depth]
                ihs.append(Rec(rec.ind, rec.motive, rec.methods, sub, rec.line))
            ty = self.whnf(ty).cod
            depth += 1
        return ihs

    # -- conversion -------------------------------------------------------
    #
    # Two types are convertible when reduction makes them the same tree.
    # That is the equality used when a proof's computed type is compared
    # with the type you wrote. It is not a type you can mention in a proof.
    # The equality you can mention is the inductive `Id`.

    def conv(self, a: Term, b: Term, ctx: list[tuple[str, Term]], line: int) -> None:
        self.budget.tick(line)
        a_n = self.whnf(a)
        b_n = self.whnf(b)
        if isinstance(a_n, Lam) and not isinstance(b_n, Lam):
            # Eta: `\x => f x` matches `f` when x is fresh. Binder types are
            # compared when both sides are lambdas (below).
            self.conv(a_n.body, App(shift(b_n, 1), BVar(0), line), _push(ctx, a_n.name, a_n.dom), line)
            return
        if isinstance(b_n, Lam) and not isinstance(a_n, Lam):
            self.conv(b_n.body, App(shift(a_n, 1), BVar(0), line), _push(ctx, b_n.name, b_n.dom), line)
            return
        if type(a_n) is not type(b_n):
            self._conv_fail(a, b, ctx, line)
        if isinstance(a_n, Sort):
            if a_n != b_n:
                if not a_n.is_prop and not b_n.is_prop:
                    self.fail(
                        line,
                        f"`Type {a_n.universe_level}` and `Type {b_n.universe_level}` are different. "
                        "This checker has no cumulativity, so a term of one `Type` is not "
                        "a term of a higher `Type`. Write the `Type` you mean.",
                    )
                self._conv_fail(a, b, ctx, line)
            return
        if isinstance(a_n, BVar):
            if a_n.index != b_n.index:
                self._conv_fail(a, b, ctx, line)
            return
        if isinstance(a_n, Const):
            if a_n.name != b_n.name:
                self._conv_fail(a, b, ctx, line)
            return
        if isinstance(a_n, Pi):
            assert isinstance(b_n, Pi)
            self.conv(a_n.dom, b_n.dom, ctx, line)
            self.conv(a_n.cod, b_n.cod, _push(ctx, a_n.name, a_n.dom), line)
            return
        if isinstance(a_n, Lam):
            assert isinstance(b_n, Lam)
            self.conv(a_n.dom, b_n.dom, ctx, line)
            self.conv(a_n.body, b_n.body, _push(ctx, a_n.name, a_n.dom), line)
            return
        if isinstance(a_n, App):
            assert isinstance(b_n, App)
            self.conv(a_n.fn, b_n.fn, ctx, line)
            self.conv(a_n.arg, b_n.arg, ctx, line)
            return
        if isinstance(a_n, Rec):
            assert isinstance(b_n, Rec)
            if a_n.ind != b_n.ind or len(a_n.methods) != len(b_n.methods):
                self._conv_fail(a, b, ctx, line)
            self.conv(a_n.motive, b_n.motive, ctx, line)
            for m1, m2 in zip(a_n.methods, b_n.methods):
                if m1.ctor != m2.ctor:
                    self._conv_fail(a, b, ctx, line)
                self.conv(m1.body, m2.body, ctx, line)
            self.conv(a_n.target, b_n.target, ctx, line)
            return
        self._conv_fail(a, b, ctx, line)

    def _conv_fail(self, a: Term, b: Term, ctx: list[tuple[str, Term]], line: int) -> None:
        self.fail(
            line,
            "these two terms are not equal, even after computing. "
            f"One side is `{self.show(a, ctx)}`. The other is `{self.show(b, ctx)}`.",
        )

    # -- inference --------------------------------------------------------

    def infer(self, term: Term, ctx: list[tuple[str, Term]]) -> tuple[Term, Term]:
        """Return (checked term, its type). Locals are already `#N`."""
        if isinstance(term, Sort):
            if term.is_prop:
                return term, TYPE(0, term.line)
            return term, TYPE(term.universe_level + 1, term.line)
        if isinstance(term, BVar):
            return term, self.lookup(term.index, ctx, term.line)
        if isinstance(term, Const):
            if term.name in self.env.defs:
                self.force_def(term.name)
                return term, self.env.defs[term.name].ty
            if term.name in self.env.ctors:
                return term, self.env.ctors[term.name].ty
            if term.name in self.env.inds:
                return term, self.env.inds[term.name].formation
            self.fail(term.line, f"unknown name `{term.name}`")
        if isinstance(term, Pi):
            dom_e, s1 = self._as_sort(term.dom, ctx, "the input of a function")
            require_role(self, term.name, isinstance(self.whnf(dom_e), Sort), term.line, self.show(dom_e, ctx))
            cod_e, s2 = self._as_sort(term.cod, _push(ctx, term.name, dom_e), "the output of a function")
            return Pi(term.name, dom_e, cod_e, term.line), self.sort_of_pi(s1, s2, term.line)
        if isinstance(term, Lam):
            dom_e, s1 = self._as_sort(term.dom, ctx, "the type written on a function")
            require_role(self, term.name, isinstance(self.whnf(dom_e), Sort), term.line, self.show(dom_e, ctx))
            body_e, body_ty = self.infer(term.body, _push(ctx, term.name, dom_e))
            return Lam(term.name, dom_e, body_e, term.line), Pi(term.name, dom_e, body_ty, term.line)
        if isinstance(term, App):
            fn_e, fn_ty = self.infer(term.fn, ctx)
            fn_ty_n = self.whnf(fn_ty)
            if not isinstance(fn_ty_n, Pi):
                self.fail(
                    term.line,
                    f"this is applied to an argument, but its type is `{self.show(fn_ty, ctx)}`, "
                    "which is not a function. A function type looks like `Ty -> Uy` or `FORALL (x : Ty), Uy`.",
                )
            arg_e = self.check(term.arg, fn_ty_n.dom, ctx)
            return App(fn_e, arg_e, term.line), subst(fn_ty_n.cod, arg_e)
        if isinstance(term, (Let, Match)):
            self.fail(
                term_line(term),
                "internal: `LET` and `MATCH` reached the kernel. "
                "Level 2 should have removed them before this pass.",
            )
        if isinstance(term, Rec):
            return self._infer_rec(term, ctx)
        if isinstance(term, RawVar):
            self.fail(term.line, f"internal: `{term.name}` was not resolved")
        self.fail(term_line(term), f"internal: cannot infer {type(term).__name__}")
        raise AssertionError

    def check(self, term: Term, expected: Term, ctx: list[tuple[str, Term]]) -> Term:
        expected_n = self.whnf(expected)
        if isinstance(term, Lam) and isinstance(expected_n, Pi):
            dom_e, _ = self._as_sort(term.dom, ctx, "the type written on a function")
            require_role(self, term.name, isinstance(self.whnf(dom_e), Sort), term.line, self.show(dom_e, ctx))
            self.conv(dom_e, expected_n.dom, ctx, term.line)
            body_e = self.check(term.body, expected_n.cod, _push(ctx, term.name, expected_n.dom))
            return Lam(term.name, dom_e, body_e, term.line)
        elaborated, got = self.infer(term, ctx)
        self.conv(got, expected, ctx, term.line)
        return elaborated

    def _as_sort(self, term: Term, ctx: list[tuple[str, Term]], what: str) -> tuple[Term, Sort]:
        elaborated, ty = self.infer(term, ctx)
        ty_n = self.whnf(ty)
        if not isinstance(ty_n, Sort):
            self.fail(
                term_line(term),
                f"{what} must be a type. A type has a sort, `Prop` or `Type n`. "
                f"This term has type `{self.show(ty, ctx)}`.",
            )
        return elaborated, ty_n

    def sort_of_pi(self, s1: Sort, s2: Sort, line: int) -> Sort:
        """Which sort a function type lives in.

        If the output is a Prop, the whole function is a Prop. The input may
        be a `Type`. That is impredicativity, and it is limited to Prop.

        If the output is a `Type`, the function lives at the max of the two
        universe levels. An input of Prop does not raise the universe level.
        Doing the Prop rule for `Type` as well would be Girard's paradox:
        one impredicative `Type` can prove False.

        https://en.wikipedia.org/wiki/Girard%27s_paradox
        """
        if s2.is_prop:
            return PROP(line)
        if s1.is_prop:
            return TYPE(s2.universe_level, line)
        return TYPE(max(s1.universe_level, s2.universe_level), line)

    # -- inductives -------------------------------------------------------

    def add_inductive(self, decl: IndDecl, verify: bool = True) -> None:
        if decl.name in self.env.known():
            self.fail(decl.line, f"`{decl.name}` is already defined")
        if not is_type_name(decl.name):
            self.fail(
                decl.line,
                f"`{decl.name}` is an inductive, so it is a type. "
                "Write at least two characters: one leading capital and then lowercase, as in `Nat`.",
            )
        params: list[Param] = []
        locs: list[str] = []
        for p in decl.params:
            ty = resolve_level2(p.ty, locs, self.env)
            # `verify` is false only while level 2 is asking what a match
            # eliminates. Positivity and the other kernel checks run later,
            # in `check_program`, on the level-0 proof.
            if verify:
                self._as_sort(ty, _param_ctx(params), f"parameter `{p.name}`")
            require_role(self, p.name, isinstance(self.whnf(ty), Sort), p.line, self.show(ty, []))
            # Context for the next parameter: this parameter is now nearest,
            # and its stored type is valid outside it, which is `ty` as just checked.
            params.append(Param(p.name, ty, p.line))
            locs = [p.name] + locs
        # `params[0]` is the outermost parameter. The context stores the
        # nearest parameter at `#0`, which is what `#N` expects.
        ctx = _param_ctx(params)
        # params[0] is outermost, but resolve wants the nearest name first.
        family = resolve_level2(decl.family, [p.name for p in reversed(params)], self.env)
        if verify:
            self._check_family(family, ctx, decl.line)
        formation = family
        for p in reversed(params):
            formation = Pi(p.name, p.ty, formation, decl.line)
        sort = self._final_sort(formation, decl.line)
        nindices = self._count_indices(formation, len(params))
        info = IndInfo(decl.name, len(params), nindices, formation, sort, [], decl.line)
        # Constructors mention the type being defined (`succ : Nat -> Nat`).
        # Put it in the environment before checking those types.
        self.env.inds[decl.name] = info
        extra = {decl.name}
        resolved_ctors: list[CtorDecl] = []
        ctor_infos: list[CtorInfo] = []
        param_names = [p.name for p in reversed(params)]
        for ctor in decl.ctors:
            if ctor.name in self.env.known() or ctor.name == decl.name or any(c.name == ctor.name for c in ctor_infos):
                self.fail(ctor.line, f"`{ctor.name}` is already used")
            surface = resolve_level2(ctor.ty, param_names, self.env, extra)
            if verify:
                self._check_constructor(surface, decl.name, len(params), ctx, ctor.line)
            closed = surface
            for p in reversed(params):
                closed = Pi(p.name, p.ty, closed, ctor.line)
            require_role(self, ctor.name, isinstance(self.whnf(closed), Sort), ctor.line, self.show(closed, []))
            ctor_infos.append(CtorInfo(ctor.name, decl.name, closed, ctor.line))
            resolved_ctors.append(CtorDecl(ctor.name, surface, ctor.line))
        info.ctors = ctor_infos
        self.env.inds[decl.name] = info
        for ctor in ctor_infos:
            self.env.ctors[ctor.name] = ctor
        decl.resolved_params = params
        decl.resolved_family = family
        decl.resolved_ctors = resolved_ctors

    def _check_family(self, family: Term, ctx: list[tuple[str, Term]], line: int) -> None:
        """Every index domain is a type, and the final result is Prop or Type n."""
        ty: Term = family
        local = ctx
        while isinstance(ty, Pi):
            dom_e, _ = self._as_sort(ty.dom, local, "an index")
            require_role(self, ty.name, isinstance(self.whnf(dom_e), Sort), ty.line, self.show(dom_e, local))
            # Replace the domain with the elaborated one by walking a copy only
            # for checking; the resolved term is already the user's.
            local = _push(local, ty.name, dom_e)
            ty = ty.cod
        if not isinstance(ty, Sort):
            # It might be a name that reduces to a sort. Infer and require a sort,
            # but the surface form must still be exactly Prop or Type n so the
            # sort does not depend on a parameter or an index.
            self.fail(
                line,
                "the sort at the end of an inductive (after the colon) must be "
                "`Prop` or `Type n`. It cannot be a name or depend on a parameter.",
            )

    def _final_sort(self, formation: Term, line: int) -> Sort:
        ty = formation
        while isinstance(self.whnf(ty), Pi):
            ty = self.whnf(ty).cod
        ty = self.whnf(ty)
        if not isinstance(ty, Sort) or contains_bvar(ty):
            self.fail(line, "the inductive's sort must be Prop or Type n, not a type that depends on its parameters")
        return ty

    def _count_indices(self, formation: Term, nparams: int) -> int:
        ty = formation
        for _ in range(nparams):
            ty = self.whnf(ty).cod
        count = 0
        while isinstance(self.whnf(ty), Pi):
            count += 1
            ty = self.whnf(ty).cod
        return count

    def _check_constructor(self, ty: Term, ind: str, nparams: int, ctx: list[tuple[str, Term]], line: int) -> None:
        """Strict positivity, and the constructor returns this inductive.

        A constructor argument may be the inductive itself (`succ : Nat -> Nat`),
        or a type that does not mention it (`conj : Pa -> Qa -> And Pa Qa`).
        It may not put the inductive to the left of an arrow
        (`bad : (Bad -> Empty) -> Bad`), which is a standard way to encode
        a paradox. This is the restriction called strict positivity.

        https://coq.inria.fr/doc/master/refman/language/core/inductive.html
        """
        local = ctx
        depth = 0
        cursor = ty
        while isinstance(cursor, Pi):
            if not self._strictly_positive(cursor.dom, ind, nparams, depth):
                self.fail(
                    line,
                    f"constructor argument `{self.show(cursor.dom, local)}` is not strictly positive. "
                    f"`{ind}` may occur as an argument (`{ind}` or `{ind} a b`), "
                    "but not inside the input of a function and not inside another argument.",
                )
            dom_e, _ = self._as_sort(cursor.dom, local, "a constructor argument")
            require_role(self, cursor.name, isinstance(self.whnf(dom_e), Sort), cursor.line, self.show(dom_e, local))
            local = _push(local, cursor.name, dom_e)
            cursor = cursor.cod
            depth += 1
        head, args = spine(self.whnf(cursor))
        if not isinstance(head, Const) or head.name != ind:
            self.fail(line, f"a constructor of `{ind}` must end by returning `{ind}`, applied to its parameters and indices")
        if len(args) < nparams:
            self.fail(line, f"the return type of this constructor does not pass all {nparams} parameter(s)")
        for i in range(nparams):
            expect = depth + nparams - 1 - i
            if not isinstance(args[i], BVar) or args[i].index != expect:
                self.fail(
                    line,
                    "parameters are fixed for the whole inductive. "
                    "Pass each parameter unchanged in the constructor's return type.",
                )
        for arg in args[nparams:]:
            if contains_const(arg, ind):
                self.fail(line, f"an index of `{ind}` cannot contain `{ind}` itself")
        # The return type must be well-formed. Infer it in the local context.
        self.infer(cursor, local)

    def _strictly_positive(self, ty: Term, ind: str, nparams: int, depth: int) -> bool:
        if not contains_const(ty, ind):
            return True
        tyn = self.whnf(ty)
        head, args = spine(tyn)
        if isinstance(head, Const) and head.name == ind:
            if len(args) < nparams:
                return False
            for i in range(nparams):
                expect = depth + nparams - 1 - i
                if not isinstance(args[i], BVar) or args[i].index != expect:
                    return False
            return all(not contains_const(a, ind) for a in args)
        if isinstance(tyn, Pi):
            # `Ty -> Ind` would be a functional recursive argument. Reject it
            # so the recursor stays the simple "one result per sub-tree" kind.
            if contains_const(tyn.dom, ind) or contains_const(tyn.cod, ind):
                return False
        return False

    # -- recursors --------------------------------------------------------

    def _infer_rec(self, rec: Rec, ctx: list[tuple[str, Term]]) -> tuple[Term, Term]:
        if rec.ind not in self.env.inds:
            self.fail(rec.line, f"unknown inductive `{rec.ind}`")
        motive_e, motive_ty = self.infer(rec.motive, ctx)
        target_e, target_ty = self.infer(rec.target, ctx)
        ind = self.env.inds[rec.ind]
        param_vals, index_vals = self._split_target(ind, target_ty, rec.line, ctx)
        self._check_motive(ind, motive_ty, param_vals, ctx, term_line(rec.motive))
        if len(rec.methods) != len(ind.ctors):
            self.fail(
                rec.line,
                f"`{ind.name}` has {len(ind.ctors)} constructor(s), so `REC` needs that many `METHOD` lines "
                f"({', '.join(c.name for c in ind.ctors) or 'none'})",
            )
        methods_e: list[RecMethod] = []
        for ctor, method in zip(ind.ctors, rec.methods):
            if method.ctor != ctor.name:
                self.fail(method.line, f"expected `METHOD {ctor.name}:`, found `METHOD {method.ctor}:`. Keep constructor order.")
            expected = self.method_type(ind, ctor, param_vals, motive_e, rec.line)
            body_e = self.check(method.body, expected, ctx)
            methods_e.append(RecMethod(ctor.name, body_e, method.line))
        result_ty = self._result_type(motive_e, index_vals, target_e)
        return Rec(rec.ind, motive_e, methods_e, target_e, rec.line), result_ty

    def _count_recursive(self, ind: IndInfo, ctor: CtorInfo, param_vals: list[Term]) -> int:
        ty = self._instantiate_params(ctor.ty, param_vals)
        count = 0
        depth = 0
        while isinstance(self.whnf(ty), Pi):
            if self.match_family(self.whnf(ty).dom, ind, param_vals, depth) is not None:
                count += 1
            ty = self.whnf(ty).cod
            depth += 1
        return count

    def _split_target(
        self, ind: IndInfo, target_ty: Term, line: int, ctx: list[tuple[str, Term]]
    ) -> tuple[list[Term], list[Term]]:
        head, args = spine(self.whnf(target_ty))
        if not isinstance(head, Const) or head.name != ind.name:
            self.fail(
                line,
                f"the target has type `{self.show(target_ty, ctx)}`, not `{ind.name}`",
            )
        need = ind.nparams + ind.nindices
        if len(args) != need:
            self.fail(
                line,
                f"`{ind.name}` expects {ind.nparams} parameter(s) and {ind.nindices} index(es); "
                f"this application has {len(args)} argument(s)",
            )
        return args[: ind.nparams], args[ind.nparams :]

    def _check_motive(
        self,
        ind: IndInfo,
        motive_ty: Term,
        param_vals: list[Term],
        ctx: list[tuple[str, Term]],
        line: int,
    ) -> None:
        """Motive type: forall indices, Ind params indices -> Sort.

        The sort is what the elimination produces. A Prop inductive that has
        a constructor may only produce a Prop. Otherwise a proof of `And p q`
        could be turned into a number, and the number could depend on which
        proof you had. `Empty` has no proof, so it may produce anything:
        from a contradiction you may conclude any type. Coq calls the larger
        rule singleton elimination; this checker only does the empty case,
        which is the one that is easy to see is safe.
        """
        index_doms, family_sort = self._index_telescope(ind, param_vals)
        ty = motive_ty
        local = ctx
        for i, dom in enumerate(index_doms):
            ty_n = self.whnf(ty)
            if not isinstance(ty_n, Pi):
                self.fail(line, f"the motive of `{ind.name}` must take {ind.nindices} index argument(s) and then the target")
            self.conv(ty_n.dom, dom, local, line)
            local = _push(local, ty_n.name, ty_n.dom)
            ty = ty_n.cod
        ty_n = self.whnf(ty)
        if not isinstance(ty_n, Pi):
            self.fail(line, "the motive must take the target after its indices")
        family = self._family_under_indices(ind, param_vals)
        self.conv(ty_n.dom, family, local, line)
        result_sort_ty = self.whnf(ty_n.cod)
        # The codomain is under one more binder. A bare Sort does not care.
        if not isinstance(result_sort_ty, Sort):
            self.fail(
                line,
                "the motive must return a type in Prop or Type n. "
                f"The checker found `{self.show(result_sort_ty, _push(local, ty_n.name, ty_n.dom))}`.",
            )
        if ind.sort.is_prop and not ind.empty_elim and not result_sort_ty.is_prop:
            self.fail(
                line,
                f"`{ind.name}` lives in Prop and has a constructor, so eliminating it may only "
                "produce a Prop. Producing a Type would let a proof smuggle out a piece of data. "
                "`Empty` is the exception: it has no constructors, so there is nothing to smuggle. "
                "To carry data, put the inductive in Type (this is how `Id` works).",
            )
        # `family_sort` is the inductive's sort. We don't unify it with the
        # motive; the check above is the restriction.
        _ = family_sort

    def _index_telescope(self, ind: IndInfo, param_vals: list[Term]) -> tuple[list[Term], Sort]:
        ty = ind.formation
        for value in param_vals:
            ty = self.whnf(ty)
            if not isinstance(ty, Pi):
                self.fail(ind.line, f"internal: `{ind.name}` ran out of parameters")
            ty = subst(ty.cod, value)
        doms: list[Term] = []
        while True:
            tyn = self.whnf(ty)
            if isinstance(tyn, Sort):
                return doms, tyn
            if not isinstance(tyn, Pi):
                self.fail(ind.line, f"internal: `{ind.name}`'s indices do not end in a sort")
            doms.append(tyn.dom)
            ty = tyn.cod

    def _family_under_indices(self, ind: IndInfo, param_vals: list[Term]) -> Term:
        """`Ind params #indices`, valid under the index binders (not under the value binder)."""
        term: Term = Const(ind.name, ind.line)
        n = ind.nindices
        for value in param_vals:
            term = App(term, shift(value, n), ind.line)
        for k in range(n):
            term = App(term, BVar(n - 1 - k), ind.line)
        return term

    def _result_type(self, motive: Term, index_vals: list[Term], target: Term) -> Term:
        return apply_many(motive, index_vals + [target], term_line(target))

    def method_type(self, ind: IndInfo, ctor: CtorInfo, param_vals: list[Term], motive: Term, line: int) -> Term:
        """The type of one constructor's method.

        Arguments first, in constructor order. Then one recursive result
        per recursive argument. The conclusion is the motive at that constructor.
        """
        ty = self._instantiate_params(ctor.ty, param_vals)
        doms: list[Term] = []
        cursor = ty
        while isinstance(self.whnf(cursor), Pi):
            doms.append(self.whnf(cursor).dom)
            cursor = self.whnf(cursor).cod
        ret = self.whnf(cursor)
        n = len(doms)
        head, ret_args = spine(ret)
        if not isinstance(head, Const) or head.name != ind.name:
            self.fail(line, f"internal: constructor `{ctor.name}` does not return `{ind.name}`")
        indices = ret_args[ind.nparams:]
        conclusion: Term = shift(motive, n)
        for idx in indices:
            conclusion = App(conclusion, idx, line)
        conclusion = App(conclusion, self._ctor_applied(ctor, param_vals, n), line)
        ih_types: list[Term] = []
        for i, dom in enumerate(doms):
            rec_indices = self.match_family(dom, ind, param_vals, i)
            if rec_indices is None:
                continue
            ih: Term = shift(motive, n)
            for idx in rec_indices:
                ih = App(ih, shift(idx, n - i), line)
            ih = App(ih, BVar(n - 1 - i), line)
            ih_types.append(ih)
        result: Term = shift(conclusion, len(ih_types))
        domains = list(doms)
        for j, ih in enumerate(ih_types):
            domains.append(shift(ih, j))
        for dom in reversed(domains):
            result = Pi("_", dom, result, line)
        return result

    def _instantiate_params(self, ty: Term, param_vals: list[Term]) -> Term:
        for value in param_vals:
            ty = self.whnf(ty)
            if not isinstance(ty, Pi):
                raise ProofError(term_line(ty), "internal: constructor has fewer parameters than the inductive")
            ty = subst(ty.cod, value)
        return ty

    def _ctor_applied(self, ctor: CtorInfo, param_vals: list[Term], nproper: int) -> Term:
        term: Term = Const(ctor.name, ctor.line)
        for value in param_vals:
            term = App(term, shift(value, nproper), ctor.line)
        for j in range(nproper):
            term = App(term, BVar(nproper - 1 - j), ctor.line)
        return term

    def match_family(self, ty: Term, ind: IndInfo, param_vals: list[Term], depth: int) -> list[Term] | None:
        """If `ty` is this inductive at the same parameters, return its indices.

        `depth` is how many proper-argument binders we are under.
        Returns None when `ty` is not a recursive call.
        """
        if not contains_const(ty, ind.name):
            return None
        head, args = spine(self.whnf(ty))
        if not isinstance(head, Const) or head.name != ind.name:
            return None
        if len(args) != ind.nparams + ind.nindices:
            return None
        for i, value in enumerate(param_vals):
            # Compare without emitting a failure: inequality just means
            # "not a recursive call on this inductive".
            if not self._try_conv(args[i], shift(value, depth)):
                return None
        return args[ind.nparams:]

    def _try_conv(self, a: Term, b: Term) -> bool:
        snapshot = self.budget.steps
        try:
            self.conv(a, b, [], term_line(a) or term_line(b) or 1)
            return True
        except ProofError:
            self.budget.steps = snapshot
            return False

    def _pi_domains(self, ty: Term) -> list[Term]:
        doms: list[Term] = []
        while isinstance(self.whnf(ty), Pi):
            tyn = self.whnf(ty)
            assert isinstance(tyn, Pi)
            doms.append(tyn.dom)
            ty = tyn.cod
        return doms

    # -- definitions ------------------------------------------------------

    def remember_def(self, decl: DefDecl) -> None:
        """Record a level-2 definition so a later `MATCH` can ask for its type.

        The body stays named until something actually needs it. This does
        not accept the definition. `check_program` does that, on indices.
        """
        if decl.name in self.env.known() or decl.name in self.lazy:
            self.fail(decl.line, f"`{decl.name}` is already defined")
        self.lazy[decl.name] = decl
        self.env.defs[decl.name] = DefInfo(decl.name, PROP(decl.line), PROP(decl.line), decl.is_theorem, decl.line)

    def force_def(self, name: str) -> None:
        decl = self.lazy.pop(name, None)
        if decl is None:
            return
        info = self.env.defs[name]
        ty = resolve_level2(decl.ty, [], self.env)
        body = resolve_level2(decl.body, [], self.env)
        self.env.defs[name] = DefInfo(name, ty, body, info.is_theorem, info.line)

    def add_def(self, decl: DefDecl) -> None:
        if decl.name in self.env.known():
            self.fail(decl.line, f"`{decl.name}` is already defined")
        with self.note(f"while checking the type of `{decl.name}`"):
            ty = resolve_level2(decl.ty, [], self.env)
            ty_e, _sort = self._as_sort(ty, [], f"`{decl.name}`'s declared type")
            require_role(self, decl.name, isinstance(self.whnf(ty_e), Sort), decl.line, self.show(ty_e, []))
        with self.note(f"while checking the body of `{decl.name}`"):
            body = resolve_level2(decl.body, [], self.env)
            if contains_const(body, decl.name) or contains_const(ty_e, decl.name):
                self.fail(
                    decl.line,
                    f"`{decl.name}` mentions itself. Definitions are not recursive. "
                    "Walk an inductive with `MATCH` or `REC`; those unfold only on a constructor.",
                )
            body_e = self.check(body, ty_e, [])
        decl.resolved_ty = ty
        decl.elaborated_ty = ty_e
        decl.elaborated_body = body_e
        self.env.defs[decl.name] = DefInfo(decl.name, ty_e, body_e, decl.is_theorem, decl.line)


# ---------------------------------------------------------------------------
# Level 2. Elaborate `LET` and `MATCH` into a complete level-1 proof.
#
# `LET` is syntax: `(FUN (x : Ty) => body) value`.
# `MATCH` needs the inductive and the type of each branch argument, so this
# pass asks `ElabAsk` those questions and writes the `REC` with names still
# in place. `ElabAsk` does not accept the proof. `Kernel` does that at
# level 0, after the names have become `#N`.
# ---------------------------------------------------------------------------

def restore_names(term: Term, names: list[str]) -> Term:
    """Turn `#N` back into names so a level-1 file can be parsed.

    `names[0]` is the nearest binder. Used for the argument types that
    `method_type` computed while answering a `MATCH` question.
    """
    if isinstance(term, BVar):
        if term.index < len(names) and names[term.index] not in ("", "_"):
            return RawVar(names[term.index], term.line)
        raise ProofError(term.line, "internal: a match argument type refers to a binder with no name")
    if isinstance(term, (Sort, Const)):
        return term
    if isinstance(term, Pi):
        return Pi(
            term.name,
            restore_names(term.dom, names),
            restore_names(term.cod, [term.name] + names),
            term.line,
        )
    if isinstance(term, Lam):
        return Lam(
            term.name,
            restore_names(term.dom, names),
            restore_names(term.body, [term.name] + names),
            term.line,
        )
    if isinstance(term, App):
        return App(restore_names(term.fn, names), restore_names(term.arg, names), term.line)
    raise ProofError(term_line(term), f"internal: cannot restore names in {type(term).__name__}")


class Elaborator:
    """Walk a level-2 proof and return the level-1 proof.

    `MATCH` questions go to `ElabAsk`, not to `Kernel`.
    """

    def __init__(self, universes: int):
        # Questions only. `Kernel` is what later accepts the proof.
        self.ask = ElabAsk(universes)

    def inductive(self, decl: IndDecl) -> IndDecl:
        named: list[tuple[str, Term]] = []
        params: list[Param] = []
        for p in decl.params:
            ty = self.elab(p.ty, named)
            params.append(Param(p.name, ty, p.line))
            named = [(p.name, ty)] + named
        family = self.elab(decl.family, named)
        ctors = [CtorDecl(c.name, self.elab(c.ty, named), c.line) for c in decl.ctors]
        fresh = IndDecl(decl.name, params, family, ctors, decl.line)
        # Record the signature so a later match can see the constructors.
        # `verify=False` leaves positivity and the other proof checks to level 0.
        self.ask.add_inductive(fresh, verify=False)
        return fresh

    def definition(self, decl: DefDecl) -> DefDecl:
        fresh = DefDecl(
            decl.name,
            self.elab(decl.ty, []),
            self.elab(decl.body, []),
            decl.is_theorem,
            decl.line,
        )
        self.ask.remember_def(fresh)
        return fresh

    def elab(self, term: Term, named: list[tuple[str, Term]]) -> Term:
        """`named[0]` is the nearest binder, and its type is still written with names."""
        if isinstance(term, (Sort, BVar, Const, RawVar)):
            return term
        if isinstance(term, Pi):
            dom = self.elab(term.dom, named)
            return Pi(term.name, dom, self.elab(term.cod, [(term.name, dom)] + named), term.line)
        if isinstance(term, Lam):
            dom = self.elab(term.dom, named)
            return Lam(term.name, dom, self.elab(term.body, [(term.name, dom)] + named), term.line)
        if isinstance(term, App):
            return App(self.elab(term.fn, named), self.elab(term.arg, named), term.line)
        if isinstance(term, Let):
            ty = self.elab(term.ty, named)
            value = self.elab(term.value, named)
            body = self.elab(term.body, [(term.name, ty)] + named)
            return App(Lam(term.name, ty, body, term.line), value, term.line)
        if isinstance(term, Match):
            return self.elab_match(term, named)
        if isinstance(term, Rec):
            return Rec(
                term.ind,
                self.elab(term.motive, named),
                [RecMethod(m.ctor, self.elab(m.body, named), m.line) for m in term.methods],
                self.elab(term.target, named),
                term.line,
            )
        raise ProofError(term_line(term), f"internal: cannot elaborate {type(term).__name__}")

    def _ask_context(self, named: list[tuple[str, Term]]) -> tuple[list[str], list[tuple[str, Term]]]:
        """Resolve the named binders, outermost first, into the context `ElabAsk` uses."""
        names: list[str] = []
        ctx: list[tuple[str, Term]] = []
        for name, ty in reversed(named):
            ty_r = resolve_level2(ty, names, self.ask.env)
            names = [name] + names
            ctx = [(name, ty_r)] + ctx
        return names, ctx

    def elab_match(self, term: Match, named: list[tuple[str, Term]]) -> Rec:
        target = self.elab(term.target, named)
        motive = self.elab(term.motive, named)
        outer_names, ctx = self._ask_context(named)
        target_r = resolve_level2(target, outer_names, self.ask.env)
        _target_e, target_ty = self.ask.infer(target_r, ctx)
        head, _args = spine(self.ask.whnf(target_ty))
        if not isinstance(head, Const) or head.name not in self.ask.env.inds:
            self.ask.fail(
                term.line,
                f"MATCH is on `{self.ask.show(target_ty, ctx)}`, which is not an inductive type",
            )
        ind = self.ask.env.inds[head.name]
        param_vals, _index_vals = self.ask._split_target(ind, target_ty, term.line, ctx)
        motive_r = resolve_level2(motive, outer_names, self.ask.env)
        if len(term.branches) != len(ind.ctors):
            self.ask.fail(
                term.line,
                f"MATCH on `{ind.name}` needs one branch per constructor, in order: "
                + ", ".join(c.name for c in ind.ctors),
            )
        methods: list[RecMethod] = []
        for ctor, branch in zip(ind.ctors, term.branches):
            if branch.ctor != ctor.name:
                self.ask.fail(
                    branch.line,
                    f"expected a branch for `{ctor.name}`, found `{branch.ctor}`. Keep constructor order.",
                )
            expected = self.ask.method_type(ind, ctor, param_vals, motive_r, branch.line)
            domains = self.ask._pi_domains(expected)
            method_names = branch.arg_names + branch.ih_names
            n_args = len(branch.arg_names)
            n_ih = len(branch.ih_names)
            if n_args + n_ih != len(domains):
                n_rec = self.ask._count_recursive(ind, ctor, param_vals)
                n_plain = len(domains) - n_rec
                extra = f" Then write `WITH` and {n_rec} name(s) for the recursive result(s)." if n_rec else ""
                self.ask.fail(
                    branch.line,
                    f"`{ctor.name}` takes {n_plain} argument(s) and has {n_rec} recursive argument(s). "
                    f"Write {n_plain} name(s) after `{ctor.name}`."
                    + extra,
                )
            named_doms: list[Term] = []
            for i, dom in enumerate(domains):
                scope = list(reversed(method_names[:i])) + outer_names
                named_doms.append(restore_names(dom, scope))
            body_named = named
            for nm, dom in zip(method_names, named_doms):
                body_named = [(nm, dom)] + body_named
            body = self.elab(branch.body, body_named)
            for nm, dom in reversed(list(zip(method_names, named_doms))):
                body = Lam(nm, dom, body, branch.line)
            methods.append(RecMethod(ctor.name, body, branch.line))
        return Rec(ind.name, motive, methods, target, term.line)


def elaborate(prog: Program) -> Program:
    """Level 2 to level 1. The result is a whole proof with no `LET` and no `MATCH`."""
    if prog.level != 2:
        raise ProofError(1, "internal: elaboration expects a level-2 proof")
    elab = Elaborator(prog.universes)
    decls = []
    with elab.ask.note("while elaborating level 2"):
        for decl in prog.decls:
            if isinstance(decl, IndDecl):
                decls.append(elab.inductive(decl))
            elif isinstance(decl, DefDecl):
                decls.append(elab.definition(decl))
            else:
                raise ProofError(1, "internal: unknown declaration")
    return Program(1, prog.universes, decls, prog.path)


# ---------------------------------------------------------------------------
# Level 1. Replace local names with `#N`.
#
# This pass checks scope: an unknown name, a repeated name, a leftover
# `LET` or `MATCH`. It does not check that a term has the type you wrote.
# ---------------------------------------------------------------------------

def bind_names(prog: Program) -> Program:
    """Level 1 to level 0. The result is a whole proof whose locals are `#N`."""
    if prog.level != 1:
        raise ProofError(1, "internal: name resolution expects a level-1 proof")
    env = Env()
    decls = []
    try:
        for decl in prog.decls:
            if isinstance(decl, IndDecl):
                decls.append(_bind_inductive(decl, env))
            elif isinstance(decl, DefDecl):
                decls.append(_bind_def(decl, env))
            else:
                raise ProofError(1, "internal: unknown declaration")
    except ProofError as err:
        if not any(note.startswith("while resolving names") for note in err.notes):
            err.notes.insert(0, "while resolving names at level 1")
        raise
    return Program(0, prog.universes, decls, prog.path)


def _bind_inductive(decl: IndDecl, env: Env) -> IndDecl:
    if decl.name in env.known():
        raise ProofError(decl.line, f"`{decl.name}` is already defined")
    params_out: list[Param] = []
    locs: list[str] = []
    for p in decl.params:
        if p.name != "_" and p.name in locs:
            raise ProofError(p.line, f"`{p.name}` is already used in an outer binder. Pick another name.")
        if p.name != "_" and p.name in env.known():
            raise ProofError(p.line, f"`{p.name}` is already declared. Pick another name.")
        ty = resolve_level1(p.ty, locs, env)
        params_out.append(Param(p.name, ty, p.line))
        locs = [p.name] + locs
    family = resolve_level1(decl.family, [p.name for p in reversed(params_out)], env)
    extra = {decl.name}
    ctors_out: list[CtorDecl] = []
    param_names = [p.name for p in reversed(params_out)]
    used: set[str] = set()
    for ctor in decl.ctors:
        if ctor.name in env.known() or ctor.name == decl.name or ctor.name in used:
            raise ProofError(ctor.line, f"`{ctor.name}` is already used")
        used.add(ctor.name)
        surface = resolve_level1(ctor.ty, param_names, env, extra)
        ctors_out.append(CtorDecl(ctor.name, surface, ctor.line))
    # The names have to be visible to later declarations. The kernel builds
    # the real inductive again when it checks the level-0 proof.
    env.inds[decl.name] = IndInfo(decl.name, len(params_out), 0, PROP(), PROP(), [], decl.line)
    for ctor in ctors_out:
        env.ctors[ctor.name] = CtorInfo(ctor.name, decl.name, ctor.ty, ctor.line)
    return IndDecl(decl.name, params_out, family, ctors_out, decl.line)


def _bind_def(decl: DefDecl, env: Env) -> DefDecl:
    if decl.name in env.known():
        raise ProofError(decl.line, f"`{decl.name}` is already defined")
    # Register the name first. A mention of it becomes a `Const`, and the
    # kernel rejects a definition that mentions itself. This pass only
    # cares that the name is not unknown.
    env.defs[decl.name] = DefInfo(decl.name, PROP(decl.line), PROP(decl.line), decl.is_theorem, decl.line)
    ty = resolve_level1(decl.ty, [], env)
    body = resolve_level1(decl.body, [], env)
    env.defs[decl.name] = DefInfo(decl.name, ty, body, decl.is_theorem, decl.line)
    return DefDecl(decl.name, ty, body, decl.is_theorem, decl.line)


# ---------------------------------------------------------------------------
# Driver. Run from the file's level down to the kernel.
# ---------------------------------------------------------------------------

def check_program(prog: Program) -> Kernel:
    """Level 0. Accept or reject a proof file whose locals are `#N`."""
    if prog.level != 0:
        raise ProofError(1, "internal: the kernel checks a level-0 proof")
    kernel = Kernel(prog.universes)
    with kernel.note("while checking at level 0"):
        for decl in prog.decls:
            if isinstance(decl, IndDecl):
                kernel.add_inductive(decl)
            elif isinstance(decl, DefDecl):
                kernel.add_def(decl)
            else:
                raise ProofError(1, "internal: unknown declaration")
    return kernel


def lower(prog: Program) -> tuple[list[Program], Kernel]:
    """Run every pass from `prog.level` down to 0.

    The returned list is the input proof, then each pass's output, ending
    at the level-0 proof the kernel checked.
    """
    stages = [prog]
    current = prog
    if current.level == 2:
        current = elaborate(current)
        stages.append(current)
    if current.level == 1:
        current = bind_names(current)
        stages.append(current)
    kernel = check_program(current)
    return stages, kernel


def success_text(prog: Program, source_level: int) -> str:
    lines: list[str] = ["proof checked"]
    if source_level >= 2:
        lines.append("level 2: elaborated `LET` and `MATCH`")
    if source_level >= 1:
        lines.append("level 1: resolved names to de Bruijn indices")
    lines.append("level 0: kernel accepted the proof")
    theorems = 0
    defs = 0
    for decl in prog.decls:
        if isinstance(decl, DefDecl):
            defs += 1
            if decl.is_theorem:
                theorems += 1
                ty = decl.elaborated_ty if decl.elaborated_ty is not None else decl.ty
                lines.append(f"proved {decl.name} : {fmt_closed(ty, 'named')}")
        elif isinstance(decl, IndDecl):
            defs += 1
    if theorems == 0:
        lines.append(f"checked {defs} declaration(s), none of them a theorem")
    else:
        others = defs - theorems
        if others:
            lines.append(f"checked {others} other declaration(s)")
    return "\n".join(lines)


def load_ascii(path: str) -> str:
    try:
        with open(path, "rb") as handle:
            data = handle.read()
    except OSError as err:
        print(f"{path}: {err.strerror}", file=sys.stdout)
        raise SystemExit(2) from err
    if data.startswith(b"\xef\xbb\xbf"):
        print(f"{path}:1: this file starts with a UTF-8 BOM. The checker accepts only ASCII.", file=sys.stdout)
        raise SystemExit(1)
    try:
        text = data.decode("ascii")
    except UnicodeDecodeError as err:
        print(
            f"{path}: byte {err.start}: not ASCII. This checker accepts only ASCII, not UTF-8.",
            file=sys.stdout,
        )
        raise SystemExit(1) from err
    return text.replace("\r\n", "\n").replace("\r", "\n")


def report(path: str, err: ProofError) -> None:
    print(f"{path}:{err.line}: {err.message}", file=sys.stdout)
    for note in err.notes:
        print(f"  {note}", file=sys.stdout)


def dump_layers(stages: list[Program], directory: str) -> list[str]:
    import os

    os.makedirs(directory, exist_ok=True)
    stem = os.path.splitext(os.path.basename(stages[0].path))[0]
    written: list[str] = []
    # Each stage is the whole proof that the next pass reads. A failed
    # check never gets here, so a dump is never a partial tower.
    for prog in stages:
        dest = os.path.join(directory, f"{stem}.level{prog.level}.txt")
        tree = os.path.join(directory, f"{stem}.level{prog.level}.tree.txt")
        with open(dest, "w", encoding="ascii", newline="\n") as handle:
            handle.write(format_program(prog))
        with open(tree, "w", encoding="ascii", newline="\n") as handle:
            handle.write(format_tree(prog))
        written.append(dest)
        written.append(tree)
    return written


def run(path: str, dump: str | None) -> int:
    text = load_ascii(path)
    try:
        prog = Parser(Lexer(text, path), path).parse()
        stages, _kernel = lower(prog)
    except ProofError as err:
        report(path, err)
        return 1
    print(success_text(stages[-1], stages[0].level), file=sys.stdout)
    if dump:
        for name in dump_layers(stages, dump):
            print(f"wrote {name}", file=sys.stdout)
    return 0


USAGE = (
    "usage: python con_leche_min.py FILE [--dump-layers DIR]\n"
    "       python con_leche_min.py --syntax\n"
    "       python con_leche_min.py --grammar"
)


def main(argv: list[str]) -> int:
    if len(argv) == 2 and argv[1] == "--syntax":
        print(syntax_text(), file=sys.stdout)
        return 0
    if len(argv) == 2 and argv[1] == "--grammar":
        print(grammar_text(), file=sys.stdout)
        return 0
    if len(argv) < 2 or argv[1] in {"-h", "--help"}:
        print(USAGE, file=sys.stdout)
        return 2 if len(argv) < 2 else 0
    path = argv[1]
    dump = None
    rest = argv[2:]
    if rest:
        if rest[0] != "--dump-layers" or len(rest) != 2:
            print(USAGE, file=sys.stdout)
            return 2
        dump = rest[1]
    return run(path, dump)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
