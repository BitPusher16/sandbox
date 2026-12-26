"""One rewrite machine for the proofs in con_leche_min and con_leche_stretch.

A proof is accepted when the normal form of the stated type and the normal
form of the type of the body are the same string. By default a run prints each change to how a line looks, with an explanation
under that line. The script starts from the declaration text, drops
`THEOREM` or `DEF` and the name, then prints the definition type, the body,
and each typing step from the body to the type of the body. Each de
Bruijn index is introduced on its own line. « » wraps the text the
sentence under that line changes. The last line of a normalized sequence
says `normal form` and has no marks.
`--trace` also prints head steps taken while typing.
The phases and the rules are listed in AGENTS_LOG.md. Run from anywhere:

    python3 rewrite.py FILE [--trace]
    python3 rewrite.py --self-test
"""

from __future__ import annotations

import difflib
import os
import sys


UNIVERSE_LIMIT = 16
FUEL = 500_000

RESERVED = {
    "DEF", "THEOREM", "FUN", "FORALL", "Prop", "Type", "REC", "MOTIVE",
    "METHOD", "TARGET", "END", "INDUCTIVE", "WHERE", "LET", "IN", "MATCH",
    "RETURN", "WITH",
}

STOP = {
    "METHOD", "TARGET", "END", "WHERE", "DEF", "THEOREM", "INDUCTIVE", "IN",
    "MOTIVE", "RETURN", "WITH",
}


class ProofError(Exception):
    def __init__(self, line: int, message: str):
        self.line = line
        self.message = message
        super().__init__(message)


def is_type_name(name: str) -> bool:
    return len(name) >= 2 and name[0].isascii() and name[0].isupper() and all(
        c.isascii() and (c.islower() or c.isdigit() or c == "_") for c in name[1:]
    )


def is_plain_name(name: str) -> bool:
    if name.startswith("_") and len(name) > 1:
        name = name[1:]
    return bool(name) and name[0].isascii() and name[0].islower() and all(
        c.isascii() and (c.islower() or c.isdigit() or c == "_") for c in name[1:]
    )


def keyword_spelling(name: str) -> str | None:
    for kw in RESERVED:
        if name.lower() == kw.lower() and name != kw:
            return kw
    return None


def check_written_name(name: str, line: int) -> None:
    """Phase 0. A gate on the shape of a word, before any rewrite."""
    if name == "_":
        return
    hint = keyword_spelling(name)
    if hint is not None:
        if hint in ("Prop", "Type"):
            raise ProofError(line, "the built-in type is `" + hint + "`, with one leading capital.")
        raise ProofError(line, "`" + name + "` is the keyword `" + hint + "`. Keywords are all caps.")
    if len(name) == 1 and name.isascii() and name.isupper():
        raise ProofError(
            line,
            "`" + name + "` is one capital letter. A type name has at least two characters, "
            "as in `Nat` or `Id`.",
        )
    if is_type_name(name) or is_plain_name(name):
        return
    raise ProofError(
        line,
        "`" + name + "` is not a legal name. A type name has one leading capital, "
        "as in `Pa` or `Nat`. Any other name is lowercase, as in `p` or `zero`.",
    )


def require_role(name: str, is_type: bool, line: int, shown: str) -> None:
    """Phase 0, after a type is known. `_` is anonymous."""
    if name in ("", "_"):
        return
    if is_type:
        if is_type_name(name):
            return
        raise ProofError(
            line,
            "`" + name + "` names a type, because its type is `" + shown + "`. "
            "A name whose type is `Prop` or `Type n` has one leading capital, as in `Pa` or `Nat`.",
        )
    if is_plain_name(name):
        return
    raise ProofError(
        line,
        "`" + name + "` starts with a capital, so it names a type. "
        "Its type is `" + shown + "`, which is not `Prop` or `Type n`. Write the name in lowercase.",
    )


# --- trees ----------------------------------------------------------------


class Sort:
    def __init__(self, is_prop: bool, level: int, line: int):
        self.is_prop = is_prop
        self.level = level
        self.line = line


class BVar:
    def __init__(self, index: int, line: int):
        self.index = index
        self.line = line


class Const:
    def __init__(self, text: str, line: int):
        self.text = text
        self.line = line


class Pi:
    def __init__(self, name: str, dom, cod, line: int):
        self.name = name
        self.dom = dom
        self.cod = cod
        self.line = line


class Lam:
    def __init__(self, name: str, dom, body, line: int):
        self.name = name
        self.dom = dom
        self.body = body
        self.line = line


class App:
    def __init__(self, fn, arg, line: int):
        self.fn = fn
        self.arg = arg
        self.line = line


class Name:
    def __init__(self, text: str, line: int):
        self.text = text
        self.line = line


class Method:
    def __init__(self, ctor: str, body, line: int):
        self.ctor = ctor
        self.body = body
        self.line = line


class Rec:
    def __init__(self, ind: str, motive, methods: list, target, line: int):
        self.ind = ind
        self.motive = motive
        self.methods = methods
        self.target = target
        self.line = line


class Arm:
    def __init__(self, ctor: str, names: list, body, line: int):
        self.ctor = ctor
        self.names = names
        self.body = body
        self.line = line


class Match:
    def __init__(self, target, motive, arms: list, line: int):
        self.target = target
        self.motive = motive
        self.arms = arms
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


class IndDecl:
    def __init__(self, name: str, params: list, family, ctors: list, line: int):
        self.name = name
        self.params = params
        self.family = family
        self.ctors = ctors
        self.line = line


class DefDecl:
    def __init__(self, name: str, ty, body, theorem: bool, line: int, source: str = ""):
        self.name = name
        self.ty = ty
        self.body = body
        self.theorem = theorem
        self.line = line
        self.source = source


def PROP(line: int = 0) -> Sort:
    return Sort(True, 0, line)


def TYPE(level: int, line: int = 0) -> Sort:
    return Sort(False, level, line)


def term_line(term) -> int:
    return term.line


def spine(term):
    args = []
    while isinstance(term, App):
        args.append(term.arg)
        term = term.fn
    args.reverse()
    return term, args


def shift(term, delta: int, cutoff: int = 0):
    """The index adjustment inside the beta, delta, and lookup rules.

    Placing `term` under `delta` new binders adds `delta` to every free
    index. An index below `cutoff` belongs to a binder inside `term`.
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
        return Rec(term.ind, _shift(term.motive, delta, cutoff), methods, _shift(term.target, delta, cutoff), term.line)
    if isinstance(term, Match):
        arms = []
        for arm in term.arms:
            arms.append(Arm(arm.ctor, list(arm.names), _shift(arm.body, delta, cutoff), arm.line))
        return Match(_shift(term.target, delta, cutoff), _shift(term.motive, delta, cutoff), arms, term.line)
    raise ProofError(term_line(term), "internal: shift")


def subst(term, repl, var: int = 0):
    """Replace the free index `#var` with `repl`.

    This is the beta rule's replacement. Indexes above `var` shrink by one
    because that binder is gone. `repl` is shifted by `var` when it is
    copied under binders the walk has entered.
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
        raise ProofError(term.line, "internal: subst before names became indexes")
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
    raise ProofError(term_line(term), "internal: subst")


def occurs(term, index: int) -> bool:
    if isinstance(term, BVar):
        return term.index == index
    if isinstance(term, (Sort, Const, Name)):
        return False
    if isinstance(term, (Pi, Lam)):
        body = term.cod if isinstance(term, Pi) else term.body
        return occurs(term.dom, index) or occurs(body, index + 1)
    if isinstance(term, App):
        return occurs(term.fn, index) or occurs(term.arg, index)
    if isinstance(term, Rec):
        if occurs(term.motive, index) or occurs(term.target, index):
            return True
        for method in term.methods:
            if occurs(method.body, index):
                return True
        return False
    return False


def unshift(term, cutoff: int = 0):
    """Drop one surrounding binder. Used by the eta rule."""
    if isinstance(term, BVar):
        if term.index < cutoff:
            return term
        if term.index == cutoff:
            raise ProofError(term.line, "internal: eta dropped a free index")
        return BVar(term.index - 1, term.line)
    if isinstance(term, (Sort, Const)):
        return term
    if isinstance(term, Pi):
        return Pi(term.name, unshift(term.dom, cutoff), unshift(term.cod, cutoff + 1), term.line)
    if isinstance(term, Lam):
        return Lam(term.name, unshift(term.dom, cutoff), unshift(term.body, cutoff + 1), term.line)
    if isinstance(term, App):
        return App(unshift(term.fn, cutoff), unshift(term.arg, cutoff), term.line)
    if isinstance(term, Rec):
        methods = []
        for method in term.methods:
            methods.append(Method(method.ctor, unshift(method.body, cutoff), method.line))
        return Rec(term.ind, unshift(term.motive, cutoff), methods, unshift(term.target, cutoff), term.line)
    raise ProofError(term_line(term), "internal: unshift")


def _root(term):
    return term


def record(log, rebuild, path, term, rule: str) -> None:
    """Remember the whole term, with `path` pointing at the redex."""
    if log is None:
        return
    log.append((rebuild(term), path, rule))


def _path_leaf(term, path) -> None:
    if path is not None:
        raise ProofError(term_line(term), "internal: rewrite path ran past a leaf")


def _here(term, path, name: str) -> str:
    if path is None or path[0] != name:
        return canonical(term)
    return canonical(term, path[1:])


def _enter(term, path, names) -> None:
    if path is None:
        return
    if path[0] not in names:
        raise ProofError(term_line(term), "internal: rewrite path `" + path[0] + "`")


def canonical(term, path=None) -> str:
    """The one string a normal term prints as. Binder names are erased.

    `path` is the child names from the root down to a redex. That subterm
    is wrapped in « ». An empty path wraps the whole term.
    """
    if path is not None and len(path) == 0:
        return "«" + canonical(term) + "»"
    if isinstance(term, Sort):
        _path_leaf(term, path)
        if term.is_prop:
            return "Prop"
        return "Type " + str(term.level)
    if isinstance(term, BVar):
        _path_leaf(term, path)
        return "#" + str(term.index)
    if isinstance(term, Const):
        _path_leaf(term, path)
        return term.text
    if isinstance(term, Pi):
        _enter(term, path, ("domain", "codomain"))
        return "(FORALL " + _here(term.dom, path, "domain") + " " + _here(term.cod, path, "codomain") + ")"
    if isinstance(term, Lam):
        _enter(term, path, ("domain", "body"))
        return "(FUN " + _here(term.dom, path, "domain") + " " + _here(term.body, path, "body") + ")"
    if isinstance(term, App):
        _enter(term, path, ("function", "argument"))
        return "(" + _here(term.fn, path, "function") + " " + _here(term.arg, path, "argument") + ")"
    if isinstance(term, Rec):
        names = ["motive", "target"]
        for method in term.methods:
            names.append("method " + method.ctor)
        _enter(term, path, tuple(names))
        text = "(REC " + term.ind + " " + _here(term.motive, path, "motive")
        for method in term.methods:
            text = text + " [" + method.ctor + " " + _here(method.body, path, "method " + method.ctor) + "]"
        return text + " " + _here(term.target, path, "target") + ")"
    if isinstance(term, Name):
        _path_leaf(term, path)
        return term.text
    return "?"


def show(term, names: list | None = None, arrows: bool = True, indexes: bool = False, index_limit: int | None = None) -> str:
    """Print `term`.

    `names` are the binders outside this term, nearest first. A Pi named
    `_` prints as `->` when `arrows` is set. `indexes` prints every
    variable as `#N`. `index_limit` prints only the first that many named
    variables as `#N`, left to right, and leaves the rest as words.
    """
    if names is None:
        names = []
    return _show(term, names, 0, arrows, indexes, [0], index_limit)


def _var_text(term: BVar, names: list, indexes: bool, seen: list, index_limit: int | None) -> str:
    """Print one variable.

    `seen` counts named uses from left to right. The first `index_limit`
    of them print as `#N`. A limit of None leaves every named use as a word.
    """
    has_word = term.index < len(names) and names[term.index] not in ("", "_")
    if indexes or not has_word:
        return "#" + str(term.index)
    if index_limit is None:
        return names[term.index]
    place = seen[0]
    seen[0] = place + 1
    if place < index_limit:
        return "#" + str(term.index)
    return names[term.index]


def _show(term, names: list, prec: int, arrows: bool, indexes: bool, seen: list, index_limit: int | None) -> str:
    if isinstance(term, Sort):
        if term.is_prop:
            return "Prop"
        return "Type " + str(term.level)
    if isinstance(term, BVar):
        return _var_text(term, names, indexes, seen, index_limit)
    if isinstance(term, (Const, Name)):
        return term.text
    if isinstance(term, Pi):
        if term.name == "_" and arrows:
            left = _show(term.dom, names, 1, arrows, indexes, seen, index_limit)
            right = _show(term.cod, ["_"] + names, 0, arrows, indexes, seen, index_limit)
            text = left + " -> " + right
        else:
            text = (
                "FORALL (" + term.name + " : " + _show(term.dom, names, 0, arrows, indexes, seen, index_limit) + "), "
                + _show(term.cod, [term.name] + names, 0, arrows, indexes, seen, index_limit)
            )
        if prec > 0:
            return "(" + text + ")"
        return text
    if isinstance(term, Lam):
        text = (
            "FUN (" + term.name + " : " + _show(term.dom, names, 0, arrows, indexes, seen, index_limit) + ") => "
            + _show(term.body, [term.name] + names, 0, arrows, indexes, seen, index_limit)
        )
        if prec > 0:
            return "(" + text + ")"
        return text
    if isinstance(term, App):
        text = (
            _show(term.fn, names, 2, arrows, indexes, seen, index_limit)
            + " " + _show(term.arg, names, 3, arrows, indexes, seen, index_limit)
        )
        if prec >= 3:
            return "(" + text + ")"
        return text
    if isinstance(term, Rec):
        text = "REC " + term.ind + " MOTIVE: " + _show(term.motive, names, 0, arrows, indexes, seen, index_limit)
        for method in term.methods:
            text = text + " METHOD " + method.ctor + ": " + _show(method.body, names, 0, arrows, indexes, seen, index_limit)
        text = text + " TARGET: " + _show(term.target, names, 0, arrows, indexes, seen, index_limit)
        if prec > 0:
            return "(" + text + ")"
        return text
    if isinstance(term, Match):
        text = (
            "MATCH " + _show(term.target, names, 3, arrows, indexes, seen, index_limit)
            + " MOTIVE: " + _show(term.motive, names, 0, arrows, indexes, seen, index_limit)
        )
        for arm in term.arms:
            extra = ""
            if arm.names:
                extra = " " + " ".join(arm.names)
            text = text + " | " + arm.ctor + extra + " => " + _show(arm.body, names, 0, arrows, indexes, seen, index_limit)
        if prec > 0:
            return "(" + text + ")"
        return text
    return "?"


def ctx_names(ctx: list) -> list:
    names = []
    for name, _ty in ctx:
        names.append(name)
    return names


# --- environment ----------------------------------------------------------


class DefInfo:
    def __init__(self, name: str, ty, body, line: int):
        self.name = name
        self.ty = ty
        self.body = body
        self.line = line


class CtorInfo:
    def __init__(self, name: str, ind: str, ty, line: int):
        self.name = name
        self.ind = ind
        self.ty = ty
        self.line = line


class IndInfo:
    def __init__(self, name: str, nparams: int, nindices: int, formation, sort, line: int):
        self.name = name
        self.nparams = nparams
        self.nindices = nindices
        self.formation = formation
        self.sort = sort
        self.line = line
        self.ctors = []
        self.prop_restricted = False


class Env:
    def __init__(self):
        self.defs = {}
        self.ctors = {}
        self.inds = {}

    def known(self) -> set:
        names = set(self.defs) | set(self.ctors) | set(self.inds)
        return names


class State:
    def __init__(self, tracing: bool = False):
        self.env = Env()
        self.fuel = FUEL
        self.tracing = tracing
        self.notes = []
        self.cut = False
        self.show_steps = False
        self.scripts = []

    def tick(self, line: int) -> None:
        self.fuel -= 1
        if self.fuel <= 0:
            raise ProofError(line, "ran out of fuel. Something is expanding without end.")

    def note(self, text: str) -> None:
        if not self.tracing or self.cut:
            return
        if len(self.notes) >= 400:
            self.notes.append("... further rewrite steps omitted")
            self.cut = True
            return
        self.notes.append(text)


# --- phase 3: computation rules ------------------------------------------
# beta, delta, iota, eta. Innermost, then the head. The loop is `norm`.
# `whnf` is the same rules, stopped at the head, used by the typing rules
# when they need to see a sort, a function type, or a constructor.


def whnf(term, st: State):
    while True:
        st.tick(term_line(term))
        if isinstance(term, App):
            fn = whnf(term.fn, st)
            if isinstance(fn, Lam):
                st.note("beta")
                term = subst(fn.body, term.arg)
                continue
            return App(fn, term.arg, term.line)
        if isinstance(term, Const) and term.text in st.env.defs:
            st.note("delta: " + term.text)
            term = st.env.defs[term.text].body
            continue
        if isinstance(term, Rec):
            target = whnf(term.target, st)
            rec = Rec(term.ind, term.motive, term.methods, target, term.line)
            red = iota(rec, st)
            if red is None:
                return rec
            st.note("iota: " + rec.ind)
            term = red
            continue
        return term


def norm(term, st: State, log=None, rebuild=_root, path=()):
    """Rewrite under every binder until no beta, delta, iota, or eta is left.

    `path` is where `term` sits in the term `rebuild` reconstructs. When
    `log` is a list, each contraction appends that whole term, the path,
    and the rule name. Children are rewritten first, then the head.
    """
    st.tick(term_line(term))
    if isinstance(term, (Sort, BVar)):
        return term
    if isinstance(term, Const):
        if term.text in st.env.defs:
            record(log, rebuild, path, term, "delta " + term.text)
            return norm(st.env.defs[term.text].body, st, log, rebuild, path)
        return term
    if isinstance(term, Pi):
        def rebuild_dom(sub, name=term.name, cod=term.cod, line=term.line, rebuild=rebuild):
            return rebuild(Pi(name, sub, cod, line))
        dom = norm(term.dom, st, log, rebuild_dom, path + ("domain",))
        def rebuild_cod(sub, name=term.name, dom=dom, line=term.line, rebuild=rebuild):
            return rebuild(Pi(name, dom, sub, line))
        cod = norm(term.cod, st, log, rebuild_cod, path + ("codomain",))
        return Pi(term.name, dom, cod, term.line)
    if isinstance(term, Lam):
        def rebuild_body(sub, name=term.name, dom=term.dom, line=term.line, rebuild=rebuild):
            return rebuild(Lam(name, dom, sub, line))
        body = norm(term.body, st, log, rebuild_body, path + ("body",))
        if (
            isinstance(body, App)
            and isinstance(body.arg, BVar)
            and body.arg.index == 0
            and not occurs(body.fn, 0)
        ):
            record(log, rebuild, path, Lam(term.name, term.dom, body, term.line), "eta")
            return norm(unshift(body.fn), st, log, rebuild, path)
        def rebuild_dom(sub, name=term.name, body=body, line=term.line, rebuild=rebuild):
            return rebuild(Lam(name, sub, body, line))
        dom = norm(term.dom, st, log, rebuild_dom, path + ("domain",))
        return Lam(term.name, dom, body, term.line)
    if isinstance(term, App):
        def rebuild_fn(sub, arg=term.arg, line=term.line, rebuild=rebuild):
            return rebuild(App(sub, arg, line))
        fn = norm(term.fn, st, log, rebuild_fn, path + ("function",))
        def rebuild_arg(sub, fn=fn, line=term.line, rebuild=rebuild):
            return rebuild(App(fn, sub, line))
        arg = norm(term.arg, st, log, rebuild_arg, path + ("argument",))
        if isinstance(fn, Lam):
            record(log, rebuild, path, App(fn, arg, term.line), "beta")
            return norm(subst(fn.body, arg), st, log, rebuild, path)
        return App(fn, arg, term.line)
    if isinstance(term, Rec):
        done = []
        i = 0
        while i < len(term.methods):
            method = term.methods[i]
            def rebuild_method(
                sub,
                i=i,
                done=list(done),
                method=method,
                motive=term.motive,
                target=term.target,
                ind=term.ind,
                line=term.line,
                rest=term.methods[i + 1 :],
                rebuild=rebuild,
            ):
                methods = done + [Method(method.ctor, sub, method.line)] + list(rest)
                return rebuild(Rec(ind, motive, methods, target, line))
            body = norm(method.body, st, log, rebuild_method, path + ("method " + method.ctor,))
            done.append(Method(method.ctor, body, method.line))
            i += 1
        def rebuild_motive(sub, done=list(done), target=term.target, ind=term.ind, line=term.line, rebuild=rebuild):
            return rebuild(Rec(ind, sub, done, target, line))
        motive = norm(term.motive, st, log, rebuild_motive, path + ("motive",))
        def rebuild_target(sub, motive=motive, done=list(done), ind=term.ind, line=term.line, rebuild=rebuild):
            return rebuild(Rec(ind, motive, done, sub, line))
        target = norm(term.target, st, log, rebuild_target, path + ("target",))
        rec = Rec(term.ind, motive, done, target, term.line)
        red = iota(rec, st)
        if red is None:
            return rec
        head, _args = spine(rec.target)
        fired = head.text if isinstance(head, Const) else rec.ind
        record(log, rebuild, path, rec, "iota " + fired)
        return norm(red, st, log, rebuild, path)
    if isinstance(term, Name):
        raise ProofError(term.line, "internal: a name reached normalization")
    raise ProofError(term_line(term), "internal: norm")


def script_lines(scripts) -> list:
    """Each printed line, then why the next line looks different."""
    out = []
    for title, entries in scripts:
        if out:
            out.append("")
        out.append(title + ":")
        for line, why in entries:
            out.append(line)
            out.append("    " + why)
    return out


def equals(a, b, st: State) -> bool:
    return canonical(norm(a, st)) == canonical(norm(b, st))


def instantiate_params(ty, param_vals, st: State):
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
    j = 0
    while j < nproper:
        term = App(term, BVar(nproper - 1 - j, ctor.line), ctor.line)
        j += 1
    return term


def proper_arity(ctor: CtorInfo, ind: IndInfo, st: State) -> int:
    ty = ctor.ty
    i = 0
    while i < ind.nparams:
        ty = whnf(ty, st)
        if not isinstance(ty, Pi):
            return 0
        ty = ty.cod
        i += 1
    count = 0
    while isinstance(whnf(ty, st), Pi):
        count += 1
        ty = whnf(ty, st).cod
    return count


def contains_const(term, name: str) -> bool:
    if isinstance(term, Const):
        return term.text == name
    if isinstance(term, (Sort, BVar, Name)):
        return False
    if isinstance(term, (Pi, Lam)):
        body = term.cod if isinstance(term, Pi) else term.body
        return contains_const(term.dom, name) or contains_const(body, name)
    if isinstance(term, App):
        return contains_const(term.fn, name) or contains_const(term.arg, name)
    if isinstance(term, Rec):
        if contains_const(term.motive, name) or contains_const(term.target, name):
            return True
        for method in term.methods:
            if contains_const(method.body, name):
                return True
        return False
    return False


def match_family(ty, ind: IndInfo, param_vals, depth: int, st: State):
    """Indexes of an argument whose type is this inductive, or None."""
    if not contains_const(ty, ind.name):
        return None
    head, args = spine(whnf(ty, st))
    if not isinstance(head, Const) or head.text != ind.name:
        return None
    if len(args) != ind.nparams + ind.nindices:
        return None
    i = 0
    while i < len(param_vals):
        if not equals(args[i], shift(param_vals[i], depth), st):
            return None
        i += 1
    return args[ind.nparams :]


def iota(rec: Rec, st: State):
    """Iota. A `REC` whose target is a constructor becomes that method.

    The method is applied to the constructor's arguments, then to one
    recursive `REC` for each argument whose type is this same inductive.
    """
    if rec.ind not in st.env.inds:
        return None
    ind = st.env.inds[rec.ind]
    head, args = spine(rec.target)
    if not isinstance(head, Const):
        return None
    ctor = st.env.ctors.get(head.text)
    if ctor is None or ctor.ind != rec.ind:
        return None
    proper_count = proper_arity(ctor, ind, st)
    if len(args) != ind.nparams + proper_count:
        return None
    param_vals = args[: ind.nparams]
    proper = args[ind.nparams :]
    method = None
    for item in rec.methods:
        if item.ctor == ctor.name:
            method = item
    if method is None:
        return None
    reduct = method.body
    for arg in proper:
        reduct = App(reduct, arg, rec.line)
    ty = instantiate_params(ctor.ty, param_vals, st)
    depth = 0
    while isinstance(whnf(ty, st), Pi):
        dom = whnf(ty, st).dom
        if match_family(dom, ind, param_vals, depth, st) is not None:
            reduct = App(
                reduct,
                Rec(rec.ind, rec.motive, rec.methods, proper[depth], rec.line),
                rec.line,
            )
        ty = whnf(ty, st).cod
        depth += 1
    return reduct


def method_type(ind: IndInfo, ctor: CtorInfo, param_vals, motive, st: State, line: int):
    """The type of one method. This is the premise of the `REC` typing rule.

    Arguments come first. Each argument whose type is this inductive adds
    one more input, the value already computed at that smaller argument.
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
        raise ProofError(line, "internal: constructor `" + ctor.name + "` does not return `" + ind.name + "`")
    indices = ret_args[ind.nparams :]
    conclusion = shift(motive, n)
    for idx in indices:
        conclusion = App(conclusion, idx, line)
    conclusion = App(conclusion, ctor_applied(ctor, param_vals, n), line)
    ih_types = []
    i = 0
    while i < len(doms):
        rec_indices = match_family(doms[i], ind, param_vals, i, st)
        if rec_indices is not None:
            ih = shift(motive, n)
            for idx in rec_indices:
                ih = App(ih, shift(idx, n - i), line)
            ih = App(ih, BVar(n - 1 - i, line), line)
            ih_types.append(ih)
        i += 1
    result = shift(conclusion, len(ih_types))
    domains = []
    for dom in doms:
        domains.append(dom)
    j = 0
    while j < len(ih_types):
        domains.append(shift(ih_types[j], j))
        j += 1
    k = len(domains) - 1
    while k >= 0:
        result = Pi("_", domains[k], result, line)
        k -= 1
    return result


# --- phase 4: typing rules ------------------------------------------------
# Each form has one rule. The rule rewrites a term in a context to a type.
# It does not rewrite the term into the stated type. The acceptance test,
# after these rules, is string equality of normal forms.


def sort_of_pi(s1: Sort, s2: Sort, line: int) -> Sort:
    """Sort of a function type.

    A `Prop` result yields `Prop`. A `Prop` input and a `Type j` result
    yield `Type j`. Two `Type` sorts yield `Type` at the higher level.
    """
    if s2.is_prop:
        return PROP(line)
    if s1.is_prop:
        return TYPE(s2.level, line)
    level = s1.level
    if s2.level > level:
        level = s2.level
    if level > UNIVERSE_LIMIT:
        raise ProofError(line, "this function type lives past Type " + str(UNIVERSE_LIMIT) + ".")
    return TYPE(level, line)


def note_change(log, rebuild, path, before, after, explanation: str) -> None:
    """Record `before` when replacing it by `after` changes the canonical line."""
    if log is None:
        return
    if canonical(rebuild(before)) == canonical(rebuild(after)):
        return
    log.append((rebuild(before), path, explanation))


def synth(term, ctx: list, st: State, log=None, rebuild=None, path=()):
    if rebuild is None:
        rebuild = _root
    st.tick(term_line(term))
    if isinstance(term, Sort):
        if term.is_prop:
            result = TYPE(0, term.line)
            why = "`Prop` is a sort. Its type is `Type 0`."
        else:
            if term.level < 0 or term.level > UNIVERSE_LIMIT:
                raise ProofError(term.line, "`Type " + str(term.level) + "` is outside 0.." + str(UNIVERSE_LIMIT) + ".")
            result = TYPE(term.level + 1, term.line)
            why = "`Type " + str(term.level) + "` is a sort. Its type is `Type " + str(term.level + 1) + "`."
        note_change(log, rebuild, path, term, result, why)
        return result
    if isinstance(term, BVar):
        if term.index < 0 or term.index >= len(ctx):
            raise ProofError(term.line, "a `#N` points past the binders in scope")
        name, stored = ctx[term.index]
        result = shift(stored, term.index + 1)
        if name in ("", "_"):
            who = "`#" + str(term.index) + "`"
        else:
            who = "`" + name + "`, which is `#" + str(term.index) + "`,"
        outside = ctx_names(ctx)[term.index + 1 :]
        why = (
            who + " has the type stored on its binder, `" + show(stored, outside) + "`, written outside that binder. "
            "Reading it shifts that stored type by " + str(term.index + 1) + "."
        )
        note_change(log, rebuild, path, term, result, why)
        return result
    if isinstance(term, Const):
        if term.text in st.env.defs:
            result = st.env.defs[term.text].ty
            kind = "definition"
        elif term.text in st.env.ctors:
            result = st.env.ctors[term.text].ty
            kind = "constructor"
        elif term.text in st.env.inds:
            result = st.env.inds[term.text].formation
            kind = "inductive"
        else:
            raise ProofError(term.line, "unknown name `" + term.text + "`")
        why = "`" + term.text + "` is a " + kind + ". Its type is `" + show(result) + "`."
        note_change(log, rebuild, path, term, result, why)
        return result
    if isinstance(term, Lam):
        dom_sort = as_sort(term.dom, ctx, st, "the type written on a function")
        if log is None:
            body_ty = synth(term.body, push(ctx, term.name, term.dom), st)
        else:
            def rebuild_body(sub, name=term.name, dom=term.dom, line=term.line, rebuild=rebuild):
                return rebuild(Lam(name, dom, sub, line))
            body_ty = synth(term.body, push(ctx, term.name, term.dom), st, log, rebuild_body, path + ("body",))
        result = Pi(term.name, term.dom, body_ty, term.line)
        why = (
            "The type of a FUN is the FORALL with the same domain and the type of the body. "
            "The domain `" + show(term.dom, ctx_names(ctx)) + "` is a type because its type is `"
            + show(dom_sort) + "`, a sort."
        )
        note_change(log, rebuild, path, Lam(term.name, term.dom, body_ty, term.line), result, why)
        return result
    if isinstance(term, Pi):
        s1 = as_sort(term.dom, ctx, st, "the input of a function")
        s2 = as_sort(term.cod, push(ctx, term.name, term.dom), st, "the output of a function")
        result = sort_of_pi(s1, s2, term.line)
        why = (
            "The type of a FORALL is a sort. The input's type is `" + show(s1) + "` and the result's type is `"
            + show(s2) + "`. The rule for those two sorts produces `" + show(result) + "`."
        )
        note_change(log, rebuild, path, term, result, why)
        return result
    if isinstance(term, App):
        if log is None:
            fn_ty_raw = synth(term.fn, ctx, st)
            rebuild_fn = None
        else:
            def rebuild_fn(sub, arg=term.arg, line=term.line, rebuild=rebuild):
                return rebuild(App(sub, arg, line))
            fn_ty_raw = synth(term.fn, ctx, st, log, rebuild_fn, path + ("function",))
        fn_ty = whnf(fn_ty_raw, st)
        if log is not None and canonical(fn_ty_raw) != canonical(fn_ty):
            note_change(
                log, rebuild_fn, path + ("function",), fn_ty_raw, fn_ty,
                "Compute the head of the function's type so a FORALL is visible.",
            )
        if not isinstance(fn_ty, Pi):
            raise ProofError(
                term.line,
                "only a function can be applied. This has type `" + show(fn_ty, ctx_names(ctx)) + "`.",
            )
        check(term.arg, fn_ty.dom, ctx, st)
        result = subst(fn_ty.cod, term.arg)
        why = (
            "The marked term is a function applied to an argument. "
            "Its type is the result side of `" + show(fn_ty, ctx_names(ctx)) + "`, "
            "with the argument substituted for the input. "
            "The argument was checked against `" + show(fn_ty.dom, ctx_names(ctx)) + "`."
        )
        note_change(log, rebuild, path, App(fn_ty, term.arg, term.line), result, why)
        return result
    if isinstance(term, Rec):
        result = synth_rec(term, ctx, st)
        why = (
            "The type of a REC is the motive applied to the target's indexes and then to the target. "
            "The motive and each method were checked against that inductive."
        )
        note_change(log, rebuild, path, term, result, why)
        return result
    if isinstance(term, Name):
        raise ProofError(term.line, "unknown name `" + term.text + "`")
    raise ProofError(term_line(term), "internal: no typing rule for this term")


def as_sort(term, ctx: list, st: State, why: str) -> Sort:
    ty = whnf(synth(term, ctx, st), st)
    if not isinstance(ty, Sort):
        raise ProofError(
            term_line(term),
            why + " must be a type. The checker found `" + show(ty, ctx_names(ctx)) + "`.",
        )
    return ty


def check(term, expected, ctx: list, st: State) -> None:
    got = synth(term, ctx, st)
    if equals(got, expected, st):
        return
    raise ProofError(
        term_line(term),
        "expected `" + show(norm(expected, st), ctx_names(ctx)) + "`, found `" + show(norm(got, st), ctx_names(ctx)) + "`.",
    )


def bind_ok(name: str, ctx: list, st: State, line: int) -> None:
    """Reject a written name that repeats an outer binder or a declaration.

    Called when a name from the file is first turned into an index. Typing
    walks binder names again only to print them, and a motive may use the
    same word as a branch. Those later walks must not treat the word as new.
    """
    if name == "_":
        return
    for old, _ty in ctx:
        if old == name:
            raise ProofError(line, "`" + name + "` is already used in an outer binder. Pick another name.")
    if name in st.env.known():
        raise ProofError(line, "`" + name + "` is already declared. Pick another name.")


def push(ctx: list, name: str, ty) -> list:
    return [(name, ty)] + ctx


def index_domains(ind: IndInfo, params, st: State) -> list:
    ty = ind.formation
    for value in params:
        ty = whnf(ty, st)
        if not isinstance(ty, Pi):
            raise ProofError(ind.line, "internal: inductive `" + ind.name + "` is missing a parameter")
        ty = subst(ty.cod, value)
    doms = []
    while isinstance(whnf(ty, st), Pi):
        ty = whnf(ty, st)
        doms.append(ty.dom)
        ty = ty.cod
    return doms


def apply_params_indices(ind: IndInfo, params, nindices: int, line: int):
    """`Ind` applied to parameters and to the index binders just pushed.

    `nindices` binders sit in front of the context the parameters were
    written in, so each parameter value is shifted by that many.
    """
    term = Const(ind.name, line)
    for value in params:
        term = App(term, shift(value, nindices), line)
    i = 0
    while i < nindices:
        term = App(term, BVar(nindices - 1 - i, line), line)
        i += 1
    return term


def check_motive(ind: IndInfo, motive_ty, params, st: State, line: int) -> None:
    doms = index_domains(ind, params, st)
    ty = motive_ty
    local = []
    # The motive type was synthesized in the user context. Index domains
    # from the family are compared after each index binder is pushed, and
    # those domains do not mention the user context once parameters have
    # been substituted. The user context stays outside this walk; `equals`
    # compares the terms, and free indexes in a parameter value were shifted
    # by `subst` when the family was instantiated.
    for dom in doms:
        ty_n = whnf(ty, st)
        if not isinstance(ty_n, Pi):
            raise ProofError(line, "the motive of `" + ind.name + "` must take " + str(ind.nindices) + " index argument(s), then the target")
        if not equals(ty_n.dom, dom, st):
            raise ProofError(line, "a motive index has the wrong type")
        local = [(ty_n.name, ty_n.dom)] + local
        ty = ty_n.cod
    ty_n = whnf(ty, st)
    if not isinstance(ty_n, Pi):
        raise ProofError(line, "the motive of `" + ind.name + "` must take the target after its indexes")
    expect = apply_params_indices(ind, params, len(doms), line)
    if not equals(ty_n.dom, expect, st):
        raise ProofError(line, "the motive must take the target after its indexes")
    result = whnf(ty_n.cod, st)
    if not isinstance(result, Sort):
        raise ProofError(line, "a motive must return `Prop` or `Type n`")
    if ind.prop_restricted and not result.is_prop:
        raise ProofError(
            line,
            "`" + ind.name + "` lives in `Prop` and has a constructor, so a `REC` on it may only produce a `Prop`. "
            "`Empty` is the exception: it has no constructors.",
        )


def split_target(ind: IndInfo, target_ty, st: State, line: int):
    head, args = spine(whnf(target_ty, st))
    if not isinstance(head, Const) or head.text != ind.name:
        raise ProofError(line, "the target has type `" + show(target_ty) + "`, not `" + ind.name + "`")
    need = ind.nparams + ind.nindices
    if len(args) != need:
        raise ProofError(
            line,
            "`" + ind.name + "` expects " + str(need) + " argument(s) after the name. This type has " + str(len(args)) + ".",
        )
    return args[: ind.nparams], args[ind.nparams :]


def synth_rec(rec: Rec, ctx: list, st: State):
    if rec.ind not in st.env.inds:
        raise ProofError(rec.line, "unknown inductive `" + rec.ind + "`")
    ind = st.env.inds[rec.ind]
    if len(rec.methods) != len(ind.ctors):
        raise ProofError(
            rec.line,
            "`" + rec.ind + "` has " + str(len(ind.ctors)) + " constructor(s), so `REC` needs that many methods.",
        )
    motive_ty = synth(rec.motive, ctx, st)
    target_ty = synth(rec.target, ctx, st)
    params, indices = split_target(ind, target_ty, st, term_line(rec.target))
    check_motive(ind, motive_ty, params, st, term_line(rec.motive))
    i = 0
    while i < len(ind.ctors):
        ctor = ind.ctors[i]
        method = rec.methods[i]
        if method.ctor != ctor.name:
            raise ProofError(
                method.line,
                "expected `METHOD " + ctor.name + "`, found `METHOD " + method.ctor + "`. Keep constructor order.",
            )
        expect = method_type(ind, ctor, params, rec.motive, st, method.line)
        check(method.body, expect, ctx, st)
        i += 1
    result = rec.motive
    for idx in indices:
        result = App(result, idx, rec.line)
    return App(result, rec.target, rec.line)


# --- inductives: installing rewrite rules --------------------------------


def final_sort(formation, st: State, line: int) -> Sort:
    ty = formation
    while isinstance(whnf(ty, st), Pi):
        ty = whnf(ty, st).cod
    ty = whnf(ty, st)
    if not isinstance(ty, Sort):
        raise ProofError(line, "the inductive's sort must be `Prop` or `Type n`")
    return ty


def count_indices(formation, nparams: int, st: State) -> int:
    ty = formation
    i = 0
    while i < nparams:
        ty = whnf(ty, st).cod
        i += 1
    count = 0
    while isinstance(whnf(ty, st), Pi):
        count += 1
        ty = whnf(ty, st).cod
    return count


def strictly_positive(ty, ind: str, nparams: int, depth: int, st: State) -> bool:
    if not contains_const(ty, ind):
        return True
    tyn = whnf(ty, st)
    head, args = spine(tyn)
    if isinstance(head, Const) and head.text == ind:
        if len(args) < nparams:
            return False
        i = 0
        while i < nparams:
            expect = depth + nparams - 1 - i
            if not isinstance(args[i], BVar) or args[i].index != expect:
                return False
            i += 1
        for arg in args:
            if contains_const(arg, ind):
                return False
        return True
    if isinstance(tyn, Pi):
        return False
    return False


def check_constructor(ty, ind: str, nparams: int, ctx: list, st: State, line: int) -> None:
    local = ctx
    depth = 0
    cursor = ty
    while isinstance(cursor, Pi):
        if not strictly_positive(cursor.dom, ind, nparams, depth, st):
            raise ProofError(
                line,
                "constructor argument `" + show(cursor.dom, ctx_names(local)) + "` is not strictly positive. "
                "`" + ind + "` may occur as an argument, but not to the left of an arrow.",
            )
        as_sort(cursor.dom, local, st, "a constructor argument")
        shown = show(cursor.dom, ctx_names(local))
        is_type = isinstance(whnf(cursor.dom, st), Sort)
        require_role(cursor.name, is_type, term_line(cursor), shown)
        bind_ok(cursor.name, local, st, term_line(cursor))
        local = push(local, cursor.name, cursor.dom)
        cursor = cursor.cod
        depth += 1
    head, args = spine(whnf(cursor, st))
    if not isinstance(head, Const) or head.text != ind:
        raise ProofError(line, "a constructor of `" + ind + "` must end by returning `" + ind + "`")
    if len(args) < nparams:
        raise ProofError(line, "the return type does not pass all " + str(nparams) + " parameter(s)")
    i = 0
    while i < nparams:
        expect = depth + nparams - 1 - i
        if not isinstance(args[i], BVar) or args[i].index != expect:
            raise ProofError(line, "pass each parameter unchanged in the constructor's return type")
        i += 1
    for arg in args[nparams:]:
        if contains_const(arg, ind):
            raise ProofError(line, "an index of `" + ind + "` cannot contain `" + ind + "` itself")


def add_inductive(decl: IndDecl, st: State) -> None:
    if decl.name in st.env.known():
        raise ProofError(decl.line, "`" + decl.name + "` is already defined")
    params = []
    locs = []
    for param in decl.params:
        ty = resolve(param.ty, locs, st)
        as_sort(ty, param_ctx(params), st, "parameter `" + param.name + "`")
        is_type = isinstance(whnf(ty, st), Sort)
        require_role(param.name, is_type, param.line, show(ty))
        bind_ok(param.name, locs, st, param.line)
        params.append(Param(param.name, ty, param.line))
        locs = push(locs, param.name, ty)
    family = resolve(decl.family, locs, st)
    check_family(family, param_ctx(params), st, decl.line)
    formation = family
    i = len(params) - 1
    while i >= 0:
        formation = Pi(params[i].name, params[i].ty, formation, decl.line)
        i -= 1
    sort = final_sort(formation, st, decl.line)
    shown = "Prop" if sort.is_prop else show(sort)
    require_role(decl.name, True, decl.line, shown)
    nindices = count_indices(formation, len(params), st)
    info = IndInfo(decl.name, len(params), nindices, formation, sort, decl.line)
    st.env.inds[decl.name] = info
    ctor_infos = []
    for ctor in decl.ctors:
        if ctor.name in st.env.known() or ctor.name == decl.name:
            raise ProofError(ctor.line, "`" + ctor.name + "` is already used")
        surface = resolve(ctor.ty, locs, st)
        check_constructor(surface, decl.name, len(params), param_ctx(params), st, ctor.line)
        closed = surface
        i = len(params) - 1
        while i >= 0:
            closed = Pi(params[i].name, params[i].ty, closed, ctor.line)
            i -= 1
        is_type = isinstance(whnf(closed, st), Sort)
        require_role(ctor.name, is_type, ctor.line, show(closed))
        ctor_infos.append(CtorInfo(ctor.name, decl.name, closed, ctor.line))
    info.ctors = ctor_infos
    info.prop_restricted = sort.is_prop and len(ctor_infos) > 0
    for ctor in ctor_infos:
        st.env.ctors[ctor.name] = ctor


def param_ctx(params: list) -> list:
    ctx = []
    for param in params:
        ctx = [(param.name, param.ty)] + ctx
    return ctx


def check_family(family, ctx: list, st: State, line: int) -> None:
    ty = family
    local = ctx
    while isinstance(ty, Pi):
        as_sort(ty.dom, local, st, "an index")
        is_type = isinstance(whnf(ty.dom, st), Sort)
        require_role(ty.name, is_type, term_line(ty), show(ty.dom, ctx_names(local)))
        bind_ok(ty.name, local, st, term_line(ty))
        local = push(local, ty.name, ty.dom)
        ty = ty.cod
    if not isinstance(ty, Sort):
        raise ProofError(line, "the sort at the end of an inductive (after the colon) must be `Prop` or `Type n`.")


# --- phase 2: names to indexes, and MATCH to REC --------------------------


def role_of_domain(dom, st: State) -> bool:
    return isinstance(whnf(dom, st), Sort)


def resolve(term, ctx: list, st: State):
    if isinstance(term, Name):
        i = 0
        while i < len(ctx):
            name, _ty = ctx[i]
            if name == term.text and name != "_":
                return BVar(i, term.line)
            i += 1
        if term.text in st.env.known():
            return Const(term.text, term.line)
        raise ProofError(term.line, "unknown name `" + term.text + "`")
    if isinstance(term, (Sort, BVar, Const)):
        return term
    if isinstance(term, Pi):
        dom = resolve(term.dom, ctx, st)
        require_role(term.name, role_of_domain(dom, st), term.line, show(dom, ctx_names(ctx)))
        bind_ok(term.name, ctx, st, term.line)
        cod = resolve(term.cod, push(ctx, term.name, dom), st)
        return Pi(term.name, dom, cod, term.line)
    if isinstance(term, Lam):
        dom = resolve(term.dom, ctx, st)
        require_role(term.name, role_of_domain(dom, st), term.line, show(dom, ctx_names(ctx)))
        bind_ok(term.name, ctx, st, term.line)
        body = resolve(term.body, push(ctx, term.name, dom), st)
        return Lam(term.name, dom, body, term.line)
    if isinstance(term, App):
        return App(resolve(term.fn, ctx, st), resolve(term.arg, ctx, st), term.line)
    if isinstance(term, Rec):
        methods = []
        for method in term.methods:
            methods.append(Method(method.ctor, resolve(method.body, ctx, st), method.line))
        return Rec(
            term.ind,
            resolve(term.motive, ctx, st),
            methods,
            resolve(term.target, ctx, st),
            term.line,
        )
    if isinstance(term, Match):
        return resolve_match(term, ctx, st)
    raise ProofError(term_line(term), "internal: resolve")


def peel_pis(ty, st: State) -> list:
    doms = []
    while isinstance(whnf(ty, st), Pi):
        ty = whnf(ty, st)
        doms.append(ty.dom)
        ty = ty.cod
    return doms


def resolve_match(match: Match, ctx: list, st: State):
    """Rewrite `MATCH` to `REC`. The method types come from the inductive rule."""
    motive = resolve(match.motive, ctx, st)
    target = resolve(match.target, ctx, st)
    target_ty = synth(target, ctx, st)
    head, _args = spine(whnf(target_ty, st))
    if not isinstance(head, Const) or head.text not in st.env.inds:
        raise ProofError(match.line, "the target has type `" + show(target_ty, ctx_names(ctx)) + "`, which is not an inductive")
    ind = st.env.inds[head.text]
    params, _indices = split_target(ind, target_ty, st, term_line(target))
    if len(match.arms) != len(ind.ctors):
        raise ProofError(
            match.line,
            "`" + ind.name + "` has " + str(len(ind.ctors)) + " constructor(s), so `MATCH` needs that many branches.",
        )
    methods = []
    i = 0
    while i < len(ind.ctors):
        ctor = ind.ctors[i]
        arm = match.arms[i]
        if arm.ctor != ctor.name:
            raise ProofError(arm.line, "expected constructor `" + ctor.name + "`, found `" + arm.ctor + "`. Keep constructor order.")
        expect = method_type(ind, ctor, params, motive, st, arm.line)
        doms = peel_pis(expect, st)
        if len(arm.names) != len(doms):
            raise ProofError(
                arm.line,
                "`" + ctor.name + "` has " + str(len(doms)) + " method input(s), and you wrote " + str(len(arm.names)) + " name(s).",
            )
        local = ctx
        j = 0
        while j < len(arm.names):
            require_role(arm.names[j], role_of_domain(doms[j], st), arm.line, show(doms[j], ctx_names(local)))
            local = push(local, arm.names[j], doms[j])
            j += 1
        body = resolve(arm.body, local, st)
        lam = body
        j = len(arm.names) - 1
        while j >= 0:
            lam = Lam(arm.names[j], doms[j], lam, arm.line)
            j -= 1
        methods.append(Method(ctor.name, lam, arm.line))
        i += 1
    return Rec(ind.name, motive, methods, target, match.line)


# --- printed script -------------------------------------------------------
# The sentence under a line says how that line becomes the next one.
# « » wraps the text that sentence changes. A normal form has no marks.
# De Bruijn indexes are introduced one named variable at a time.

NF = "normal form. No beta, delta, iota, or eta redex remains."


def mark_cover(before: str, after: str) -> str:
    """Wrap one span of `before` in « », from the first change through the last."""
    if before == after:
        return before
    matcher = difflib.SequenceMatcher(a=before, b=after, autojunk=False)
    start = None
    end = None
    for tag, i1, i2, _j1, _j2 in matcher.get_opcodes():
        if tag == "equal":
            continue
        if start is None:
            start = i1
        end = i2
    if start is None:
        return before
    if start == end:
        return before[:start] + "«»" + before[end:]
    return before[:start] + "«" + before[start:end] + "»" + before[end:]


def mark_layout(raw: str) -> str:
    """Mark whitespace that is not already a single space."""
    out = []
    i = 0
    n = len(raw)
    while i < n:
        if raw[i] in " \t\n\r":
            j = i
            while j < n and raw[j] in " \t\n\r":
                j += 1
            run = raw[i:j]
            if run == " " and i > 0 and j < n:
                out.append(run)
            else:
                out.append("«" + run + "»")
            i = j
        else:
            out.append(raw[i])
            i += 1
    return "".join(out)


def mark_piece(line: str, piece: str) -> str:
    at = line.find(piece)
    if at < 0:
        return line
    return line[:at] + "«" + piece + "»" + line[at + len(piece) :]


class Steps:
    """Logical lines, and the marked line shown for each of them.

    `add` records a change. The line already showing is printed with « »
    around the text that changes. A typing or computation step passes
    `marked` so the whole redex is wrapped, rather than only the characters
    that differ. `finish` closes the block. A normal form stays unmarked.
    The declaration's last sentence splits at `:=`, so that piece is marked.
    """

    def __init__(self, first: str):
        self.logical = [first]
        self.display = []
        self.whys = []

    def add(self, new: str, why: str, marked: str | None = None) -> None:
        old = self.logical[-1]
        if old == new:
            return
        if marked is None:
            marked = mark_cover(old, new)
        self.display.append(marked)
        self.whys.append(why)
        self.logical.append(new)

    def finish(self, why: str):
        last = self.logical[-1]
        if why.startswith("split at `:=`"):
            last = mark_piece(last, " := ")
        self.display.append(last)
        self.whys.append(why)
        if len(self.display) != len(self.whys):
            raise ProofError(1, "internal: a script line has no explanation")
        return list(zip(self.display, self.whys))


def drop_name_colon(flat: str, name: str):
    if not flat.startswith(name):
        return None
    i = len(name)
    while i < len(flat) and flat[i] in " \t":
        i += 1
    if i >= len(flat) or flat[i] != ":":
        return None
    i += 1
    while i < len(flat) and flat[i] in " \t":
        i += 1
    return flat[i:]


def surface_script(decl: DefDecl):
    """Steps that take the declaration text down to a type and a body."""
    raw = decl.source if decl.source else decl.name
    steps = Steps(raw)
    flat = " ".join(raw.split())
    steps.add(
        flat,
        "Line breaks and indentation are layout. They are not part of the declaration.",
        marked=mark_layout(raw),
    )
    flat = steps.logical[-1]
    if flat.startswith("THEOREM "):
        steps.add(
            flat[len("THEOREM ") :],
            "drop `THEOREM`. The keyword says this declaration is reported as `proved`. It is not part of the type or the body.",
        )
        flat = steps.logical[-1]
    elif flat.startswith("DEF "):
        steps.add(
            flat[len("DEF ") :],
            "drop `DEF`. The keyword says this declaration is reported as `defined`. It is not part of the type or the body.",
        )
        flat = steps.logical[-1]
    rest = drop_name_colon(flat, decl.name)
    if rest is not None:
        steps.add(
            rest,
            "drop `" + decl.name + "` and the colon after it. The name labels the declaration. "
            "The colon separates the name from the definition type. Neither is part of the two terms that will be normalized.",
        )
        flat = steps.logical[-1]
    if flat.endswith("."):
        steps.add(flat[:-1].rstrip(), "drop the period. A period ends the declaration.")
        flat = steps.logical[-1]
    if " := " in flat:
        why = "split at `:=`. The left side is the definition type. The right side is the body."
    else:
        why = "The declaration text is one piece."
    return decl.name, steps.finish(why)


def decl_sides(decl: DefDecl):
    flat = " ".join(decl.source.split()) if decl.source else ""
    if flat.startswith("THEOREM "):
        flat = flat[len("THEOREM ") :]
    elif flat.startswith("DEF "):
        flat = flat[len("DEF ") :]
    rest = drop_name_colon(flat, decl.name)
    if rest is not None:
        flat = rest
    if flat.endswith("."):
        flat = flat[:-1].rstrip()
    if " := " in flat:
        left, right = flat.split(" := ", 1)
        return left.strip(), right.strip()
    return show(decl.ty), show(decl.body)


def _binder_where(binders: list, place: str) -> str:
    if not binders:
        return place
    shown = []
    for name in binders:
        if name == "_":
            shown.append("the unnamed binder")
        else:
            shown.append("`" + name + "`")
    prefix = "under " + ", then ".join(shown)
    if place:
        return prefix + ", " + place
    return prefix


def collect_named_vars(term, names: list, binders: list, place: str, out: list) -> None:
    """Named variables in the same left-to-right order `_show` prints.

    Each entry is `(word, index, where)`. Anonymous `_` is already `#N`.
    """
    if isinstance(term, BVar):
        if term.index < len(names) and names[term.index] not in ("", "_"):
            out.append((names[term.index], term.index, _binder_where(binders, place)))
        return
    if isinstance(term, (Sort, Const, Name)):
        return
    if isinstance(term, Pi):
        collect_named_vars(term.dom, names, binders, "where the input type is written", out)
        collect_named_vars(term.cod, [term.name] + names, binders + [term.name], "in the result", out)
        return
    if isinstance(term, Lam):
        collect_named_vars(term.dom, names, binders, "where the input type is written", out)
        collect_named_vars(term.body, [term.name] + names, binders + [term.name], "in the body", out)
        return
    if isinstance(term, App):
        collect_named_vars(term.fn, names, binders, place, out)
        collect_named_vars(term.arg, names, binders, place, out)
        return
    if isinstance(term, Rec):
        collect_named_vars(term.motive, names, binders, "in the motive", out)
        for method in term.methods:
            collect_named_vars(method.body, names, binders, "in method `" + method.ctor + "`", out)
        collect_named_vars(term.target, names, binders, "in the target", out)
        return
    if isinstance(term, Match):
        collect_named_vars(term.target, names, binders, "in the target", out)
        collect_named_vars(term.motive, names, binders, "in the motive", out)
        for arm in term.arms:
            collect_named_vars(arm.body, names, binders, "in branch `" + arm.ctor + "`", out)


def extend_indexes(steps: Steps, term) -> None:
    """Turn each named variable into `#N` on its own line."""
    found = []
    collect_named_vars(term, [], [], "", found)
    n = 0
    while n < len(found):
        word, index, where = found[n]
        n += 1
        shown = show(term, arrows=False, index_limit=n)
        why = "`#0` is the nearest binder. `" + word + "` is `#" + str(index) + "` " + where + "."
        if steps.logical[-1] == shown:
            raise ProofError(term_line(term), "internal: indexing `" + word + "` did not change the line")
        steps.add(shown, why)
    if steps.logical[-1] != show(term, arrows=False, indexes=True):
        raise ProofError(term_line(term), "internal: a named variable was not indexed")


def arrow_pairs(term, names: list, out: list) -> None:
    if isinstance(term, (Sort, BVar, Const, Name)):
        return
    if isinstance(term, Pi):
        if term.name == "_":
            out.append((show(term, names, arrows=True), show(term, names, arrows=False)))
        arrow_pairs(term.dom, names, out)
        arrow_pairs(term.cod, [term.name] + names, out)
        return
    if isinstance(term, Lam):
        arrow_pairs(term.dom, names, out)
        arrow_pairs(term.body, [term.name] + names, out)
        return
    if isinstance(term, App):
        arrow_pairs(term.fn, names, out)
        arrow_pairs(term.arg, names, out)
        return
    if isinstance(term, Rec):
        arrow_pairs(term.motive, names, out)
        for method in term.methods:
            arrow_pairs(method.body, names, out)
        arrow_pairs(term.target, names, out)
        return
    if isinstance(term, Match):
        arrow_pairs(term.motive, names, out)
        arrow_pairs(term.target, names, out)
        for arm in term.arms:
            arrow_pairs(arm.body, names, out)


def arrow_why(term) -> str:
    pairs = []
    arrow_pairs(term, [], pairs)
    if not pairs:
        return "An arrow is a function type whose binder has no name."
    bits = []
    for before, after in pairs[:8]:
        bits.append("`" + before + "` is `" + after + "`")
    text = "An arrow is a function type whose binder has no name. " + ". ".join(bits) + "."
    if len(pairs) > 8:
        text = text + " Further arrows are the same abbreviation."
    return text


def bridge_why(before: str, resolved) -> str:
    """Explain a print change that happens before indexes and computation.

    The test is on the two printed lines. A `MATCH` nested under `FUN` is
    still a match becoming a recursor, and `END` is only a closer.
    """
    flat = " ".join(before.split())
    after = show(resolved)
    parts = []
    if "LET " in flat and "LET " not in after:
        parts.append("`LET x : T := v IN b` is the application `(FUN (x : T) => b) v`.")
    if "MATCH " in flat and "MATCH " not in after:
        parts.append(
            "MATCH is REC. The motive is the REC motive. Each branch is wrapped in FUN, "
            "constructor arguments first and then one input for each recursive argument. Those FUNs are the methods."
        )
    if ("RETURN " in flat or " WITH " in flat) and "RETURN " not in after and " WITH " not in after:
        parts.append(
            "`RETURN motive WITH` is `MOTIVE: motive`. "
            "`ctor args WITH ih` writes the branch names in two groups. They are one list: "
            "constructor arguments first, then one name for each recursive argument."
        )
    if flat.endswith("END") and not after.endswith("END"):
        parts.append("`END` closes the match or the recursor. It is not part of the term.")
    if not parts:
        return "This text is one tree. It prints as `" + after + "`."
    return " ".join(parts)


def norm_why(rule: str, path) -> str:
    if len(path) == 0:
        where = "the whole term"
    else:
        where = " / ".join(path)
    if rule.startswith("delta "):
        name = rule[len("delta ") :]
        return (
            "delta " + name + ". Replace `" + name + "` with the body of its definition. "
            "« » marks that redex, at " + where + "."
        )
    if rule == "beta":
        return (
            "beta. The marked function is applied to an argument. Substitute the argument into the body. "
            "« » marks that redex, at " + where + "."
        )
    if rule.startswith("iota "):
        name = rule[len("iota ") :]
        return (
            "iota " + name + ". The marked REC has a target built by `" + name + "`. Apply that constructor's method. "
            "« » marks the REC, at " + where + "."
        )
    if rule == "eta":
        return (
            "eta. The marked FUN applies a function to the bound variable, and that variable is not free in the function. "
            "Drop the FUN. « » marks it, at " + where + "."
        )
    return rule + " at " + where + "."


BINDER_WORDS = (
    "Binder words are dropped and each binder is parenthesized. The indexes stay, "
    "so this line does not depend on the words written on binders."
)


def extend_marked(steps: Steps, log, final, explain) -> None:
    """Each rule is one step. « » wraps that rule's whole redex."""
    i = 0
    while i < len(log):
        before, path, rule = log[i]
        here = canonical(before)
        marked = canonical(before, path)
        if i + 1 < len(log):
            nxt = canonical(log[i + 1][0])
        else:
            nxt = canonical(final)
        if steps.logical[-1] != here:
            steps.add(here, "The term printed here is the result of the previous rule.")
        steps.add(nxt, explain(rule, path), marked=marked)
        i += 1


def extend_norm(steps: Steps, term, st: State):
    log = []
    final = norm(term, st, log)
    extend_marked(steps, log, final, norm_why)
    if steps.logical[-1] != canonical(final):
        steps.add(canonical(final), "The term printed here is the result of the previous rule.")
    return final


def typing_why(rule: str, _path) -> str:
    return rule


def extend_typing(steps: Steps, log, final) -> None:
    extend_marked(steps, log, final, typing_why)


def term_entries(source_line: str, parsed, resolved, st: State, closing: str):
    """One side of `:=`, from the written text to normal form.

    Parsed tree, then arrows as FORALL, then LET / MATCH / END, then one
    de Bruijn index at a time, then binder words, then computation.
    """
    steps = Steps(source_line)
    parsed_text = show(parsed)
    if steps.logical[-1] != parsed_text:
        steps.add(parsed_text, bridge_why(steps.logical[-1], parsed))
    arrow_text = show(parsed, arrows=False)
    if steps.logical[-1] != arrow_text:
        steps.add(arrow_text, arrow_why(parsed))
    resolved_text = show(resolved, arrows=False)
    if steps.logical[-1] != resolved_text:
        steps.add(resolved_text, bridge_why(steps.logical[-1], resolved))
    extend_indexes(steps, resolved)
    steps.add(canonical(resolved), BINDER_WORDS)
    extend_norm(steps, resolved, st)
    return steps.finish(closing)


def type_entries(body, got, tlog, st: State, closing: str):
    """The body, then each typing step that changes the line, then normalization of that type."""
    steps = Steps(canonical(body))
    extend_typing(steps, tlog, got)
    extend_norm(steps, got, st)
    return steps.finish(closing)


def check_def(decl: DefDecl, st: State) -> str:
    if decl.name in st.env.known():
        raise ProofError(decl.line, "`" + decl.name + "` is already defined")
    if decl.name in RESERVED or decl.name == "_":
        raise ProofError(decl.line, "`" + decl.name + "` cannot be the name of a definition")
    if st.show_steps:
        st.scripts.append(surface_script(decl))
    ty = resolve(decl.ty, [], st)
    as_sort(ty, [], st, "the declared type")
    require_role(decl.name, role_of_domain(ty, st), decl.line, show(ty))
    body = resolve(decl.body, [], st)
    tlog = []
    got = synth(body, [], st, tlog if st.show_steps else None)
    if st.show_steps:
        left, right = decl_sides(decl)
        ty_entries = term_entries(left, decl.ty, ty, st, NF)
        body_entries = term_entries(right, decl.body, body, st, NF)
        got_entries = type_entries(body, got, tlog, st, NF + " This line is compared with the definition type.")
        st.scripts.append((decl.name + " definition type", ty_entries))
        st.scripts.append((decl.name + " body", body_entries))
        st.scripts.append((decl.name + " type of the body", got_entries))
        ty_nf = norm(ty, st)
        got_nf = norm(got, st)
    else:
        ty_nf = norm(ty, st)
        got_nf = norm(got, st)
    if canonical(ty_nf) != canonical(got_nf):
        raise ProofError(
            decl.line,
            "expected `" + canonical(ty_nf) + "`, found `" + canonical(got_nf) + "`.",
        )
    st.env.defs[decl.name] = DefInfo(decl.name, ty, body, decl.line)
    kind = "proved" if decl.theorem else "defined"
    return kind + " " + decl.name + " : " + show(ty)


def check_decls(decls: list, st: State) -> list:
    lines = []
    for decl in decls:
        if isinstance(decl, IndDecl):
            add_inductive(decl, st)
            lines.append("INDUCTIVE " + decl.name)
        elif isinstance(decl, DefDecl):
            lines.append(check_def(decl, st))
        else:
            raise ProofError(1, "internal: unknown declaration")
    return lines


# --- phase 1: surface syntax ---------------------------------------------
# LET is rewritten to an application here. Arrows are `FORALL` with `_`.
# MATCH stays a node until phase 2, because its rewrite needs method types.
# `# LEVEL` and `# UNIVERSES` are read and ignored: they do not change a proof.


class Tok:
    def __init__(self, kind: str, text: str, line: int, start: int):
        self.kind = kind
        self.text = text
        self.line = line
        self.start = start


def lex(text: str) -> list:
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
        if ch in " \t\r":
            i += 1
            continue
        if ch == "-" and i + 1 < n and text[i + 1] == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == "#":
            j = i + 1
            if j < n and text[j].isdigit():
                start = j
                while j < n and text[j].isdigit():
                    j += 1
                toks.append(Tok("idx", text[start:j], line, i))
                i = j
                continue
            toks.append(Tok("hash", "#", line, i))
            i += 1
            continue
        if ch.isalpha() or ch == "_":
            start = i
            i += 1
            while i < n and (text[i].isalnum() or text[i] == "_"):
                i += 1
            toks.append(Tok("name", text[start:i], line, start))
            continue
        if ch.isdigit():
            start = i
            i += 1
            while i < n and text[i].isdigit():
                i += 1
            toks.append(Tok("num", text[start:i], line, start))
            continue
        if text.startswith(":=", i) or text.startswith("=>", i) or text.startswith("->", i):
            toks.append(Tok("sym", text[i : i + 2], line, i))
            i += 2
            continue
        if ch in "():,.|":
            toks.append(Tok("sym", ch, line, i))
            i += 1
            continue
        raise ProofError(line, "unexpected character `" + ch + "`")
    toks.append(Tok("eof", "", line, n))
    return toks


class Parser:
    def __init__(self, toks: list, source: str):
        self.toks = toks
        self.source = source
        self.i = 0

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

    def at_sym(self, word: str) -> bool:
        tok = self.cur()
        return tok.kind == "sym" and tok.text == word

    def next_is_sym(self, word: str) -> bool:
        tok = self.toks[self.i + 1]
        return tok.kind == "sym" and tok.text == word

    def take_sym(self, word: str) -> None:
        if not self.at_sym(word):
            self.fail("expected `" + word + "`")
        self.i += 1

    def take_name(self) -> str:
        if self.cur().kind != "name":
            self.fail("expected a name")
        text = self.cur().text
        self.i += 1
        return text

    def take_word(self, word: str) -> None:
        if not self.at_name(word):
            self.fail("expected `" + word + "`")
        self.i += 1

    def take_ident(self) -> str:
        line = self.cur().line
        name = self.take_name()
        if name in RESERVED:
            raise ProofError(line, "`" + name + "` is a keyword")
        check_written_name(name, line)
        return name

    def take_num(self) -> int:
        if self.cur().kind != "num":
            self.fail("expected a number")
        value = int(self.cur().text)
        self.i += 1
        return value


def parse(text: str) -> list:
    parser = Parser(lex(text), text)
    decls = []
    while parser.cur().kind != "eof":
        if parser.cur().kind == "hash":
            parser.i += 1
            word = parser.take_name()
            if word not in ("LEVEL", "UNIVERSES"):
                parser.fail("`#" + word + "` is not a directive this checker reads")
            parser.take_num()
            continue
        if parser.at_sym("."):
            parser.i += 1
            continue
        if parser.at_name("INDUCTIVE"):
            decls.append(parse_inductive(parser))
            continue
        if parser.at_name("DEF") or parser.at_name("THEOREM"):
            decls.append(parse_def(parser))
            continue
        parser.fail("expected `DEF`, `THEOREM`, or `INDUCTIVE`")
    return decls


def parse_def(p: Parser) -> DefDecl:
    start = p.cur().start
    line = p.cur().line
    kind = p.take_name()
    name = p.take_ident()
    p.take_sym(":")
    ty = parse_term(p)
    p.take_sym(":=")
    body = parse_term(p)
    if p.at_sym("."):
        p.i += 1
    last = p.toks[p.i - 1]
    source = p.source[start : last.start + len(last.text)]
    return DefDecl(name, ty, body, kind == "THEOREM", line, source)


def parse_inductive(p: Parser) -> IndDecl:
    line = p.cur().line
    p.take_word("INDUCTIVE")
    name = p.take_ident()
    params = []
    while p.at_sym("("):
        params.append(parse_param(p))
    p.take_sym(":")
    family = parse_term(p)
    p.take_word("WHERE")
    ctors = []
    while p.at_sym("|"):
        cline = p.cur().line
        p.take_sym("|")
        cname = p.take_ident()
        p.take_sym(":")
        cty = parse_term(p)
        ctors.append(CtorDecl(cname, cty, cline))
    if p.at_name("END"):
        p.take_word("END")
    if p.at_sym("."):
        p.i += 1
    return IndDecl(name, params, family, ctors, line)


def parse_param(p: Parser) -> Param:
    line = p.cur().line
    p.take_sym("(")
    if p.at_name("_"):
        p.i += 1
        name = "_"
    else:
        name = p.take_ident()
    p.take_sym(":")
    ty = parse_term(p)
    p.take_sym(")")
    return Param(name, ty, line)


def parse_term(p: Parser):
    if p.at_name("FUN"):
        return parse_fun(p)
    if p.at_name("FORALL"):
        return parse_forall(p)
    if p.at_name("LET"):
        return parse_let(p)
    if p.at_name("MATCH"):
        return parse_match(p)
    if p.at_name("REC"):
        return parse_rec(p)
    return parse_arrow(p)


def parse_fun(p: Parser) -> Lam:
    line = p.cur().line
    p.take_word("FUN")
    name, dom = parse_binder(p)
    p.take_sym("=>")
    body = parse_term(p)
    return Lam(name, dom, body, line)


def parse_forall(p: Parser) -> Pi:
    line = p.cur().line
    p.take_word("FORALL")
    name, dom = parse_binder(p)
    p.take_sym(",")
    cod = parse_term(p)
    return Pi(name, dom, cod, line)


def parse_binder(p: Parser):
    """`(name : type)` or, in level 0, `(type)` with no name."""
    p.take_sym("(")
    if p.at_name() and p.next_is_sym(":"):
        if p.at_name("_"):
            p.i += 1
            name = "_"
        else:
            name = p.take_ident()
        p.take_sym(":")
        ty = parse_term(p)
    else:
        name = "_"
        ty = parse_term(p)
    p.take_sym(")")
    return name, ty


def parse_let(p: Parser) -> App:
    """`LET x : T := v IN b` and `LET (x : T) := v IN b` are both `(FUN (x : T) => b) v`."""
    line = p.cur().line
    p.take_word("LET")
    if p.at_sym("("):
        name, ty = parse_binder(p)
    else:
        if p.at_name("_"):
            p.i += 1
            name = "_"
        else:
            name = p.take_ident()
        p.take_sym(":")
        ty = parse_term(p)
    p.take_sym(":=")
    value = parse_term(p)
    p.take_word("IN")
    body = parse_term(p)
    return App(Lam(name, ty, body, line), value, line)


def parse_arrow(p: Parser):
    left = parse_app(p)
    if p.at_sym("->"):
        line = p.cur().line
        p.i += 1
        right = parse_term(p)
        return Pi("_", left, right, line)
    return left


def can_start_arg(p: Parser) -> bool:
    if p.at_sym("("):
        return True
    if p.cur().kind == "idx":
        return True
    if p.at_name() and p.cur().text not in STOP:
        return True
    return False


def parse_app(p: Parser):
    fn = parse_atom(p)
    while can_start_arg(p):
        arg = parse_atom(p)
        fn = App(fn, arg, term_line(fn))
    return fn


def parse_atom(p: Parser):
    tok = p.cur()
    if p.at_sym("("):
        p.i += 1
        term = parse_term(p)
        p.take_sym(")")
        return term
    if p.at_name("Prop"):
        line = tok.line
        p.i += 1
        return PROP(line)
    if p.at_name("Type"):
        line = tok.line
        p.i += 1
        level = p.take_num()
        return TYPE(level, line)
    if tok.kind == "idx":
        p.i += 1
        return BVar(int(tok.text), tok.line)
    if tok.kind == "name":
        if tok.text in ("FUN", "FORALL", "LET", "MATCH", "REC"):
            return parse_term(p)
        line = tok.line
        text = p.take_name()
        if text in RESERVED:
            p.fail("`" + text + "` is a keyword")
        check_written_name(text, line)
        return Name(text, line)
    p.fail("expected a term")


def parse_rec(p: Parser) -> Rec:
    line = p.cur().line
    p.take_word("REC")
    ind = p.take_ident()
    p.take_word("MOTIVE")
    p.take_sym(":")
    motive = parse_term(p)
    methods = []
    while p.at_name("METHOD"):
        mline = p.cur().line
        p.take_word("METHOD")
        ctor = p.take_ident()
        p.take_sym(":")
        body = parse_term(p)
        methods.append(Method(ctor, body, mline))
    p.take_word("TARGET")
    p.take_sym(":")
    target = parse_term(p)
    p.take_word("END")
    return Rec(ind, motive, methods, target, line)


def parse_match(p: Parser) -> Match:
    """Stretch `MOTIVE:` and the older `RETURN ... WITH` are the same node.

    `succ k WITH ih` is the same name list as `succ k ih`: arguments, then
    the results already computed for recursive arguments.
    """
    line = p.cur().line
    p.take_word("MATCH")
    target = parse_term(p)
    if p.at_name("MOTIVE"):
        p.take_word("MOTIVE")
        p.take_sym(":")
    elif p.at_name("RETURN"):
        p.take_word("RETURN")
    else:
        p.fail("expected `MOTIVE` or `RETURN`")
    motive = parse_term(p)
    if p.at_name("WITH"):
        p.take_word("WITH")
    arms = []
    while p.at_sym("|"):
        aline = p.cur().line
        p.take_sym("|")
        ctor = p.take_ident()
        names = []
        while p.at_name() and not p.at_name("WITH") and p.cur().text not in STOP:
            if p.at_name("_"):
                p.i += 1
                names.append("_")
            else:
                names.append(p.take_ident())
        if p.at_name("WITH"):
            p.take_word("WITH")
            while p.at_name() and p.cur().text not in STOP:
                if p.at_name("_"):
                    p.i += 1
                    names.append("_")
                else:
                    names.append(p.take_ident())
        p.take_sym("=>")
        body = parse_term(p)
        arms.append(Arm(ctor, names, body, aline))
    p.take_word("END")
    return Match(target, motive, arms, line)


# --- prelude --------------------------------------------------------------
# Chapter 2 and chapter 3 of con_leche_stretch build Nat, Idnat, Empty, and
# And in Python. Here those are ordinary inductives, installed only when a
# file uses the name and does not declare it. The rules are the same rules
# a file gets by declaring them.


NAT_PRELUDE = """
INDUCTIVE Nat : Type 0 WHERE
| zero : Nat
| succ : Nat -> Nat
END
INDUCTIVE Idnat : Nat -> Nat -> Type 0 WHERE
| reflnat : FORALL (a : Nat), Idnat a a
END
"""

LOGIC_PRELUDE = """
INDUCTIVE Empty : Prop WHERE
END
INDUCTIVE And (Pa : Prop) (Qa : Prop) : Prop WHERE
| conj : Pa -> Qa -> And Pa Qa
END
"""

NAT_NAMES = {"Nat", "zero", "succ", "Idnat", "reflnat"}
LOGIC_NAMES = {"Empty", "And", "conj"}


def collect_names(term, acc: set) -> None:
    if isinstance(term, Name):
        acc.add(term.text)
        return
    if isinstance(term, (Sort, BVar, Const)):
        return
    if isinstance(term, (Pi, Lam)):
        collect_names(term.dom, acc)
        collect_names(term.cod if isinstance(term, Pi) else term.body, acc)
        return
    if isinstance(term, App):
        collect_names(term.fn, acc)
        collect_names(term.arg, acc)
        return
    if isinstance(term, Rec):
        acc.add(term.ind)
        collect_names(term.motive, acc)
        collect_names(term.target, acc)
        for method in term.methods:
            acc.add(method.ctor)
            collect_names(method.body, acc)
        return
    if isinstance(term, Match):
        collect_names(term.target, acc)
        collect_names(term.motive, acc)
        for arm in term.arms:
            acc.add(arm.ctor)
            collect_names(arm.body, acc)


def collect_decl(decl, used: set, declared: set) -> None:
    if isinstance(decl, IndDecl):
        declared.add(decl.name)
        for param in decl.params:
            collect_names(param.ty, used)
        collect_names(decl.family, used)
        for ctor in decl.ctors:
            declared.add(ctor.name)
            collect_names(ctor.ty, used)
        return
    if isinstance(decl, DefDecl):
        declared.add(decl.name)
        collect_names(decl.ty, used)
        collect_names(decl.body, used)


def needs(used: set, declared: set, names: set) -> bool:
    for name in names:
        if name in used and name not in declared:
            return True
    return False


def check_text(text: str, tracing: bool = False, show_steps: bool = False):
    decls = parse(text)
    st = State(tracing)
    try:
        used = set()
        declared = set()
        for decl in decls:
            collect_decl(decl, used, declared)
        if needs(used, declared, NAT_NAMES):
            check_decls(parse(NAT_PRELUDE), st)
        if needs(used, declared, LOGIC_NAMES):
            check_decls(parse(LOGIC_PRELUDE), st)
        st.show_steps = show_steps
        lines = check_decls(decls, st)
    except ProofError as err:
        err.steps_state = st
        raise
    return lines, st


HERE = os.path.dirname(os.path.abspath(__file__))
STRETCH = os.path.join(HERE, "..", "con_leche_stretch", "examples")
MIN_EX = os.path.join(HERE, "..", "con_leche_min", "examples")


def read_text(path: str) -> str:
    with open(path, "r", encoding="utf-8") as handle:
        return handle.read()


def expect_ok(path: str, snippet: str) -> None:
    try:
        lines, _notes = check_text(read_text(path), False)
    except ProofError as err:
        raise SystemExit(path + " failed:\n" + str(err.line) + ": " + err.message) from err
    blob = "\n".join(lines)
    if snippet not in blob:
        raise SystemExit(path + " did not mention `" + snippet + "`:\n" + blob)


def expect_fail(path: str, snippet: str) -> None:
    try:
        lines, _notes = check_text(read_text(path), False)
    except ProofError as err:
        if snippet not in err.message:
            raise SystemExit(path + " failed with:\n" + err.message + "\nwanted:\n" + snippet) from err
        return
    raise SystemExit(path + " was accepted:\n" + "\n".join(lines))


def expect_spell(text: str, snippet: str) -> None:
    try:
        lines, _notes = check_text(text, False)
    except ProofError as err:
        if snippet not in err.message:
            raise SystemExit(text + "\nfailed with:\n" + err.message + "\nwanted:\n" + snippet) from err
        return
    raise SystemExit("spelling example was accepted:\n" + text + "\n" + "\n".join(lines))


def expect_eta() -> None:
    """`FUN (x : A) => f x` rewrites to `f` when `x` is not free in `f`."""
    st = State(False)
    f = Const("f", 1)
    lam = Lam("Pr", PROP(1), App(shift(f, 1), BVar(0, 1), 1), 1)
    if canonical(norm(lam, st)) != canonical(f):
        raise SystemExit("eta did not contract a function applied to its binder")


def self_test() -> int:
    expect_ok(os.path.join(STRETCH, "01", "identity.txt"), "proved identity")
    expect_ok(os.path.join(STRETCH, "01", "identity_type.txt"), "defined identity_type")
    expect_ok(os.path.join(STRETCH, "01", "apply_id.txt"), "proved apply_id")
    expect_fail(os.path.join(STRETCH, "01", "fail_apply.txt"), "only a function")
    expect_fail(os.path.join(STRETCH, "01", "fail_unknown.txt"), "unknown name")
    expect_fail(os.path.join(STRETCH, "01", "fail_impredicative.txt"), "Type 1")
    expect_ok(os.path.join(STRETCH, "02", "add_zero_right.txt"), "proved add_zero_right")
    expect_ok(os.path.join(STRETCH, "02", "zero_add.txt"), "proved zero_add")
    expect_fail(os.path.join(STRETCH, "02", "fail_apply_zero.txt"), "only a function")
    expect_ok(os.path.join(STRETCH, "03", "empty.txt"), "proved ex_falso_nat")
    expect_ok(os.path.join(STRETCH, "03", "and_swap.txt"), "proved and_swap")
    expect_fail(os.path.join(STRETCH, "03", "fail_prop_elim.txt"), "may only produce a `Prop`")
    expect_ok(os.path.join(STRETCH, "04", "id_sym.txt"), "proved id_sym")
    expect_ok(os.path.join(STRETCH, "04", "add_zero.txt"), "proved add_zero_right")
    expect_ok(os.path.join(STRETCH, "04", "zero_add.txt"), "proved zero_add")
    expect_ok(os.path.join(STRETCH, "04", "logic.txt"), "proved and_swap")
    expect_fail(os.path.join(STRETCH, "04", "fail_positive.txt"), "not strictly positive")
    expect_fail(os.path.join(STRETCH, "04", "fail_prop_elim.txt"), "may only produce a `Prop`")
    expect_ok(os.path.join(STRETCH, "05", "let_id.txt"), "proved let_id")
    expect_ok(os.path.join(STRETCH, "05", "match_add.txt"), "proved add_zero_right")
    expect_fail(os.path.join(STRETCH, "05", "fail_pattern.txt"), "method input")
    expect_ok(os.path.join(STRETCH, "05", "bool_not.txt"), "proved notb_notb")
    expect_ok(os.path.join(STRETCH, "05", "bool_and.txt"), "proved andb_idem")
    expect_ok(os.path.join(STRETCH, "05", "bool_or.txt"), "proved orb_notb")
    expect_ok(os.path.join(STRETCH, "05", "bool_and_comm.txt"), "proved andb_comm")
    expect_ok(os.path.join(STRETCH, "05", "bool_demorgan.txt"), "proved demorgan_and")
    expect_ok(os.path.join(MIN_EX, "01_identity.txt"), "proved identity_prop")
    expect_ok(os.path.join(MIN_EX, "02_nat_add_zero.txt"), "proved add_zero_right")
    expect_ok(os.path.join(MIN_EX, "03_empty.txt"), "proved ex_falso_nat")
    expect_ok(os.path.join(MIN_EX, "04_and_swap.txt"), "proved and_swap")
    expect_fail(os.path.join(MIN_EX, "05_fail_apply.txt"), "only a function")
    expect_fail(os.path.join(MIN_EX, "06_fail_prop_elim.txt"), "may only produce a `Prop`")
    expect_fail(os.path.join(MIN_EX, "07_fail_positive.txt"), "not strictly positive")
    expect_ok(os.path.join(MIN_EX, "08_level0_identity.txt"), "proved identity_prop")
    expect_ok(os.path.join(MIN_EX, "09_let.txt"), "proved let_id")
    expect_ok(os.path.join(MIN_EX, "10_underscore.txt"), "proved keep_first")
    expect_ok(os.path.join(MIN_EX, "11_level1.txt"), "proved identity_prop")
    expect_ok(os.path.join(MIN_EX, "12_paren_fun.txt"), "proved apply_id")
    expect_ok(os.path.join(MIN_EX, "13_id_sym.txt"), "proved id_sym")
    expect_spell(
        "THEOREM t : FORALL (P : Prop), P -> P := FUN (P : Prop) => FUN (p : P) => p.",
        "one capital letter",
    )
    expect_spell(
        "THEOREM t : FORALL (Pa : Prop), Pa -> Pa := fun (Pa : Prop) => FUN (p : Pa) => p.",
        "keyword `FUN`",
    )
    expect_spell(
        "THEOREM t : FORALL (pa : Prop), pa -> pa := FUN (pa : Prop) => FUN (p : pa) => p.",
        "names a type",
    )
    expect_spell("DEF bad : Prop := bad.", "names a type")
    expect_spell(
        "DEF bad : FORALL (ty : Type 0), ty := FUN (ty : Type 0) => ty.",
        "names a type",
    )
    expect_spell(
        "DEF bad : FORALL (Ty : Type 0), Ty := FUN (Ty : Type 0) => FUN (Value : Ty) => Value.",
        "lowercase",
    )
    expect_spell("DEF bad : prop := bad.", "built-in type is `Prop`")
    expect_spell("INDUCTIVE nat : Type 0 WHERE | zero : nat END", "names a type")
    expect_spell("INDUCTIVE empty : Prop WHERE END", "names a type")
    expect_eta()
    _lines, st = check_text(read_text(os.path.join(STRETCH, "02", "add_zero_right.txt")), False, True)
    blob = "\n".join(script_lines(st.scripts))
    for snippet in ("definition type:", "delta add", "«", "normal form", "type of the body:"):
        if snippet not in blob:
            raise SystemExit("steps missing `" + snippet + "`:\n" + blob[:1500])
    _lines, st = check_text(read_text(os.path.join(STRETCH, "01", "identity.txt")), False, True)
    blob = "\n".join(script_lines(st.scripts))
    for snippet in (
        "drop `THEOREM`", "drop `identity`", "type of a FUN", "normal form",
        "«THEOREM »", "«Pa -> Pa»", "FORALL (_ : #0), «Pa»", "FUN (p : #0) => «p»",
    ):
        if snippet not in blob:
            raise SystemExit("identity steps missing `" + snippet + "`:\n" + blob[:2000])
    _lines, st = check_text(read_text(os.path.join(STRETCH, "05", "let_id.txt")), False, True)
    blob = "\n".join(script_lines(st.scripts))
    if "`LET x : T := v IN b`" not in blob:
        raise SystemExit("let steps missing the LET explanation:\n" + blob[:2000])
    _lines, st = check_text(read_text(os.path.join(STRETCH, "05", "match_add.txt")), False, True)
    blob = "\n".join(script_lines(st.scripts))
    for snippet in ("`END` closes", "MATCH is REC"):
        if snippet not in blob:
            raise SystemExit("match steps missing `" + snippet + "`:\n" + blob[:2000])
    print("rewrite checker: self-test ok")
    return 0


USAGE = "usage: python3 rewrite.py FILE [--trace]\n       python3 rewrite.py --self-test\n"


def main(argv: list[str]) -> int:
    if len(argv) >= 2 and argv[1] == "--self-test":
        return self_test()
    if len(argv) < 2 or argv[1] in ("-h", "--help"):
        print(USAGE)
        return 0 if len(argv) >= 2 else 2
    path = argv[1]
    tracing = False
    for flag in argv[2:]:
        if flag == "--trace":
            tracing = True
        else:
            print(USAGE)
            return 2
    try:
        text = read_text(path)
    except OSError as err:
        print(path + ":1: " + str(err))
        return 1
    try:
        lines, st = check_text(text, tracing, True)
    except ProofError as err:
        found = getattr(err, "steps_state", None)
        if found is not None and found.scripts:
            for line in script_lines(found.scripts):
                print(line)
            print()
        print(path + ":" + str(err.line) + ": " + err.message)
        return 1
    for line in script_lines(st.scripts):
        print(line)
    if st.scripts:
        print()
    print("proof checked")
    for line in lines:
        print(line)
    if tracing:
        for note in st.notes:
            print(note)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
