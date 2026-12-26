#!/usr/bin/env python3
"""A tiny proof checker where proofs and data are the same language.

    python3 check.py FILE.txt [--quiet]

THE ONE IDEA.  Every expression has a TYPE, which says what kind of thing it is:

    zero : Nat                  "zero is a natural number"
    add  : Nat -> Nat -> Nat    "add turns two numbers into a number"
    p    : add(zero, a) = a     "p is a PROOF that zero plus a is a"

A statement is just a type, and a proof is just a value of that type.  So
"is this proof correct?" means "does this expression have this type?".

To answer it, we rewrite the proof from the inside out.  Each checked piece is
replaced by <what it proves>, until the whole proof reads <the goal>.

    IMPLICATION is a function type.  A proof of  Aa -> Bb  is a function that,
    given a proof of Aa, returns a proof of Bb.
    INDUCTION is recursion.  MATCH splits on how a value was built, and WITH
    names the result of the recursive call on the smaller part.

Reading order:  COMPUTE, then THE RULES, then DECLARATIONS.
"""
import sys
from syntax import (App, Arrow, CAPITAL, Cong, Eq, Fun, LOWER, Match, Parser,
                    ProofError, Proved, Refl, Sort, Sym, Trans, Var, children,
                    free_names, replace, show, substitute, text, with_child)

PROP, TYPE = Sort("Prop"), Sort("Type")
BIG = Sort("(bigger than Type)")     # the type of Type; you cannot write it


def same(a, b):
    """Identical strings, once the names of function arguments are ignored:
    (x : Nat) -> x = x   and   (y : Nat) -> y = y   say the same thing."""
    def number(t, depth=0):
        if isinstance(t, (Fun, Arrow)):
            part = "body" if isinstance(t, Fun) else "result"
            new = "#%d" % depth
            inner = substitute(getattr(t, part), {t.name: Var(new)})
            return replace(t, name=new, domain=number(t.domain, depth),
                           **{part: number(inner, depth + 1)})
        for i, c in enumerate(children(t)):
            t = with_child(t, i, number(c, depth))
        return t
    return text(number(a)) == text(number(b))


def has_match(t):
    while isinstance(t, Fun):
        t = t.body
    return isinstance(t, Match)


class Checker:
    def __init__(self, log=print):
        self.log = log
        self.types = {}      # name of a global -> its type
        self.data = {}       # data type name -> {constructor: [field types]}
        self.defs = {}       # DEF name -> (parameter names, body)
        self.locals = set()  # every local name ever used
        self.line = None     # the proof as currently rewritten (for printing)
        self.depth = 0
        self.count = 0      # number of the current step

    # ============================================================== COMPUTE
    # Computing means simplifying an expression.  add(x, zero) IS x: no proof
    # needed.  Three rules, applied one at a time until none fits.

    def compute_once(self, t, path=(), bound=()):
        """Return (path, replacement, explanation) for the next step, or None.

        `bound` names the binders around t.  Those variables are the arguments,
        not globals: `(one : Nat) -> one` must not unfold DEF one.
        """
        if isinstance(t, (Fun, Arrow)):
            # The domain is outside this binder.  The body is inside it.
            found = self.compute_once(t.domain, path + (0,), bound)
            if found:
                return found
            inner = t.body if isinstance(t, Fun) else t.result
            found = self.compute_once(inner, path + (1,), bound + (t.name,))
            if found:
                return found
        else:
            for i, c in enumerate(children(t)):          # innermost first
                found = self.compute_once(c, path + (i,), bound)
                if found:
                    return found
        head, args = t, []
        while isinstance(head, App):                 # split f(a, b) into f, [a, b]
            head, args = head.fun, [head.arg] + args

        # RULE apply-function:  (FUN (x : A) => body)(a)   becomes body with x = a
        if isinstance(t, App) and isinstance(t.fun, Fun):
            new = substitute(t.fun.body, {t.fun.name: t.arg})
            return path, new, "apply-function: put the argument into the function body"

        if not (isinstance(head, Var) and head.name in self.defs
                and head.name not in bound):
            return None
        params, body = self.defs[head.name]
        if len(args) != len(params):
            return None
        env = dict(zip(params, args))

        # RULE unfold:  replace a defined name by its definition
        if not isinstance(body, Match):
            return path, substitute(body, env), "unfold: use the definition of " + head.name

        # RULE match:  the value shows which constructor built it: take that CASE
        ctor, parts = env[body.name], []
        while isinstance(ctor, App):
            ctor, parts = ctor.fun, [ctor.arg] + parts
        for case in body.cases:
            if isinstance(ctor, Var) and ctor.name == case.ctor and ctor.name not in bound:
                env.update(zip(case.fields, parts))
                # each WITH name means: the same function, on the smaller part
                smaller = self.recursive_fields(case)
                for result, part in zip(case.results, smaller):
                    call = head
                    for p, a in zip(params, args):
                        call = App(call, env[part] if p == body.name else a)
                    env[result] = call
                why = "compute-match: definition of %s, CASE %s" % (head.name, case.ctor)
                return path, substitute(case.body, env), why
        return None                                  # value unknown: stay as is

    def recursive_fields(self, case):
        """The fields that have the same type as the value being matched."""
        for owner, ctors in self.data.items():
            if case.ctor in ctors:
                return [n for n, ty in zip(case.fields, ctors[case.ctor])
                        if ty == owner]

    def compute(self, t, path=None, label="PROOF"):
        """Simplify completely.  If `path` is given, print each step."""
        for _ in range(10000):
            found = self.compute_once(t)
            if not found:
                return t
            where, new, why = found
            t = self.put(t, where, new)
            if path is not None:          # path + (0,) is the inside of <...>
                self.step(path + (0,) + where, new, why, label)
        raise ProofError("computation is taking too long", t.pos)

    # ========================================================== THE PRINTOUT
    def put(self, tree, path, new):
        if not path:
            return new
        i = path[0]
        return with_child(tree, i, self.put(children(tree)[i], path[1:], new))

    def say(self, s=""):
        self.log("    " * self.depth + s)

    def step(self, path, new, rule, line="PROOF"):
        """Print ONE rule application: which rule, the line before, the line after.
        `line` says which line is being rewritten: GOAL or PROOF."""
        after = self.put(self.line, path, new)
        old = self.line
        for i in path:                       # walk down to the piece replaced
            old = children(old)[i]
        self.count += 1
        self.say()
        self.say("  step %d, RULE %s" % (self.count, rule))
        self.say("    here:  %s  becomes  %s" % (text(old), text(new)))
        for tag, tree, mark in (("before", self.line, "-"), ("after", after, "^")):
            s, (start, end) = show(tree, path)
            label = "    %-5s %-6s  " % (line, tag)
            self.say(label + s)
            self.say(" " * (len(label) + start) + mark * (end - start))
        self.line = after

    # ============================================================= THE RULES
    # infer(t) answers "what is the type of t?".
    # check(t, goal) answers "does t have the type goal?".
    # `scope` holds the local names and their types.  `path` says where t sits
    # in the printed line; None means "work silently".

    def lookup(self, name, scope, pos):
        if name in scope:
            return scope[name]
        if name in self.types:
            return self.types[name]
        raise ProofError("'%s' is not available here" % name, pos)

    def sort_of(self, statement_or_type, scope):
        """Is this expression a type?  Return Prop, Type or BIG."""
        s = self.compute(self.infer(statement_or_type, scope))
        if not isinstance(s, Sort):
            raise ProofError("'%s' is not a type or a statement"
                             % text(statement_or_type), statement_or_type.pos)
        return s

    def is_proof(self, its_type, scope):
        return self.sort_of(its_type, scope) == PROP

    def conclude(self, its_type, scope, path, why):
        """A rule has found a type.  If this is a proof, show the rewrite."""
        if path is not None and self.is_proof(its_type, scope):
            self.step(path, Proved(its_type), why)
            return self.compute(its_type, path)
        return self.compute(its_type)

    def infer(self, t, scope, path=None):
        sub = lambda i: None if path is None else path + (i,)

        # RULE sort:  Prop : Type,  and  Type : something bigger
        if isinstance(t, Sort):
            if t == BIG:
                raise ProofError("that type is too big", t.pos)
            return TYPE if t == PROP else BIG

        # RULE name:  a name has the type it was declared with
        if isinstance(t, Var):
            return self.conclude(self.lookup(t.name, scope, t.pos), scope, path,
                                 "name: %s proves what it was declared as" % t.name)

        # RULE apply:  f : (x : A) -> B   and   a : A    give   f(a) : B with x = a
        # For statements this is: from "Aa implies Bb" and "Aa", get "Bb".
        if isinstance(t, App):
            f = self.infer(t.fun, scope, sub(0))
            if not isinstance(f, Arrow):
                raise ProofError("'%s' is not a function" % text(t.fun), t.pos)
            self.check(t.arg, f.domain, scope, sub(1))
            result = substitute(f.result, {f.name: t.arg})
            return self.conclude(result, scope, path,
                                 "apply: from <A -> B> and an A, we get <B>")

        # RULE function:  if body : B assuming x : A,  then  FUN : (x : A) -> B
        # For statements: to prove "Aa implies Bb", assume Aa and prove Bb.
        if isinstance(t, Fun):
            self.sort_of(t.domain, scope)
            inner = self.bind(scope, t.name, self.compute(t.domain), t.pos)
            body = self.infer(t.body, inner, sub(1))
            return self.conclude(Arrow(t.name, t.domain, body), scope, path,
                                 "function: assuming %s we got the body" % t.name)

        # RULE arrow:  A -> B is itself a type.  If B is a statement, so is it.
        if isinstance(t, Arrow):
            a = self.sort_of(t.domain, scope)
            domain = self.compute(t.domain)
            name, result = t.name, t.result
            if name != "_":
                # the Capital / lowercase rule applies to this name too
                self.naming(name.rstrip("'"), domain, t.pos)
                # An arrow may reuse a name.  Inside it, give the new variable a
                # name nothing else has, so that older types which mention the
                # old name keep their meaning, and no DEF can be confused with it.
                while name in scope or name in self.types:
                    name += "'"
                if name != t.name:
                    result = substitute(result, {t.name: Var(name)})
            inner = dict(scope)
            inner[name] = domain
            b = self.sort_of(result, inner)
            return b if b == PROP else max(a, b, key=[PROP, TYPE, BIG].index)

        # RULE equation:  a = b is a statement if a and b are data of one type
        if isinstance(t, Eq):
            left = self.infer(t.left, scope)
            if self.sort_of(left, scope) != TYPE:
                raise ProofError("only data can be compared with =", t.pos)
            self.check(t.right, left, scope)
            return PROP

        # RULE refl:  anything equals itself
        if isinstance(t, Refl) and t.of is not None:
            statement = Eq(t.of, t.of, pos=t.pos)
            self.sort_of(statement, scope)
            return self.conclude(statement, scope, path, "refl: anything equals itself")

        # RULE sym:  an equation can be turned around
        if isinstance(t, Sym):
            e = self.equation(t.proof, scope, sub(0))
            return self.conclude(Eq(e.right, e.left), scope, path,
                                 "sym: <a = b> gives <b = a>")

        # RULE trans:  two equations sharing a middle can be joined
        if isinstance(t, Trans):
            p = self.equation(t.first, scope, sub(0))
            q = self.equation(t.second, scope, sub(1))
            if not same(p.right, q.left):
                raise ProofError("TRANS: the middles differ: %s versus %s"
                                 % (text(p.right), text(q.left)), t.pos)
            return self.conclude(Eq(p.left, q.right), scope, path,
                                 "trans: <a = b> and <b = c> give <a = c>")

        # RULE cong:  the same function of equal things gives equal things
        if isinstance(t, Cong):
            f = self.infer(t.fun, scope)
            if not isinstance(f, Arrow) or f.name in free_names(f.result):
                raise ProofError("CONG needs an ordinary function first", t.pos)
            e = self.equation(t.proof, scope, sub(1))
            self.check(e.left, f.domain, scope)
            new = Eq(App(t.fun, e.left), App(t.fun, e.right), pos=t.pos)
            self.sort_of(new, scope)
            return self.conclude(new, scope, path,
                                 "cong: f and <a = b> give <f(a) = f(b)>")

        raise ProofError("write this where the goal is already known", t.pos)

    def equation(self, proof, scope, path):
        e = self.infer(proof, scope, path)
        if not isinstance(e, Eq):
            raise ProofError("this must prove an equation, but proves %s"
                             % text(e), proof.pos)
        return e

    def check(self, t, goal, scope, path=None):
        goal = self.compute(goal)

        # A function whose goal is known: pass the goal down to the body
        if isinstance(t, Fun) and isinstance(goal, Arrow):
            self.sort_of(t.domain, scope)
            if not same(self.compute(t.domain), goal.domain):
                raise ProofError("FUN assumes %s but the goal gives %s" % (
                    text(t.domain), text(goal.domain)), t.pos)
            inner = self.bind(scope, t.name, goal.domain, t.pos)
            result = substitute(goal.result, {goal.name: Var(t.name)})
            self.check(t.body, result, inner, None if path is None else path + (1,))
            self.conclude(Arrow(t.name, goal.domain, result), scope, path,
                          "function: assuming %s we proved the rest" % t.name)

        # A bare REFL takes its subject from the goal's left side
        elif isinstance(t, Refl) and t.of is None:
            if not isinstance(goal, Eq):
                raise ProofError("REFL can only prove an equation", t.pos)
            self.check(Refl(goal.left, pos=t.pos), goal, scope, path)

        elif isinstance(t, Match):
            self.match(t, goal, scope)
            if path is not None:
                self.step(path, Proved(goal), "match: every CASE is proved, so the goal holds")

        else:                      # otherwise: find its type, compare strings
            found = self.infer(t, scope, path)
            if not same(found, goal):
                raise ProofError("types differ\n    wanted  %s\n    got     %s"
                                 % (text(goal), text(found)), t.pos)

    # RULE match (induction):  prove the goal for each way the value can be
    # built.  For a smaller part, you may assume the goal is already proved:
    # that is just a recursive call, and it must end because parts shrink.
    def match(self, t, goal, scope):
        value_type = scope.get(t.name)
        if not (isinstance(value_type, Var) and value_type.name in self.data):
            raise ProofError("MATCH needs a local data value", t.pos)
        ctors = self.data[value_type.name]
        if sorted(c.ctor for c in t.cases) != sorted(ctors):
            raise ProofError("need exactly one CASE for each of: "
                             + ", ".join(ctors), t.pos)
        # Assumptions that talk about t.name were made about the OLD value, so
        # they are hidden inside the cases.  (Put them in the goal with -> .)
        hidden = {t.name}
        for name, ty in scope.items():          # in the order they were added
            if free_names(ty) & hidden:
                hidden.add(name)
        if free_names(goal) & (hidden - {t.name}):
            raise ProofError("the goal depends on a hidden assumption", t.pos)

        for case in t.cases:
            field_types = ctors[case.ctor]
            if len(case.fields) != len(field_types):
                raise ProofError("%s has %d field(s)" % (case.ctor,
                                 len(field_types)), case.pos)
            inner = {k: v for k, v in scope.items() if k not in hidden}
            value = Var(case.ctor)
            for name, ty in zip(case.fields, field_types):
                inner = self.bind(inner, name, Var(ty), case.pos, also=scope)
                value = App(value, Var(name))
            smaller = self.recursive_fields(case)
            if len(case.results) > len(smaller):
                raise ProofError("too many names after WITH", case.pos)
            for name, part in zip(case.results, smaller):
                assumed = substitute(goal, {t.name: Var(part)})
                inner = self.bind(inner, name, assumed, case.pos, also=scope)
            case_goal = substitute(goal, {t.name: value})
            self.prove(case.body, case_goal, inner,
                       "CASE %s = %s" % (t.name, text(value)), case.results)

    def prove(self, proof, goal, scope, title, assumptions=()):
        """Check one goal.  If it is a statement, show the whole rewrite."""
        if not self.is_proof(goal, scope):
            return self.check(proof, goal, scope)    # data: nothing to show
        outer, self.line = self.line, proof
        outer_count, self.count = self.count, 0
        self.depth += title.startswith("CASE")
        self.say()
        self.say(title)
        for name in assumptions:
            self.say("  ASSUMING %s : %s" % (name, text(self.compute(scope[name]))))
        self.say("  GOAL     <%s>" % text(goal))
        self.say("  PROOF    %s" % text(proof))
        goal = self.compute_goal(goal)
        self.check(proof, goal, scope, path=())
        self.say("  SAME: proof and goal are identical:  <%s>" % text(goal))
        self.depth -= title.startswith("CASE")
        self.line, self.count = outer, outer_count

    def compute_goal(self, goal):
        proof, self.line = self.line, Proved(goal)
        if self.compute_once(goal):
            self.say("  first simplify the GOAL")
            goal = self.compute(goal, path=(), label="GOAL")
            self.say()
            self.say("  now rewrite the PROOF")
        self.line = proof
        return goal

    # ========================================================== DECLARATIONS
    def bind(self, scope, name, ty, pos, also=()):
        """Add a local name, after checking that it is allowed."""
        if name != "_":
            if name in scope or name in also or name in self.types:
                raise ProofError("'%s' is already in use" % name, pos)
            self.naming(name, ty, pos)
            self.locals.add(name)
        new = dict(scope)
        new[name] = ty
        return new

    def naming(self, name, ty, pos):
        """Types and statements are Capitalised; data and proofs are lowercase."""
        ty = self.compute(ty)        # the type may be hidden behind a DEF
        while isinstance(ty, Arrow):
            ty = ty.result
        pattern = CAPITAL if isinstance(ty, Sort) else LOWER
        if not pattern.match(name):
            raise ProofError("'%s' should be %s" % (name, "Capitalised (2+ letters)"
                             if pattern is CAPITAL else "all lowercase"), pos)

    def declare_global(self, name, ty, pos):
        if name in self.types or name in self.locals:
            raise ProofError("'%s' is already in use" % name, pos)
        self.naming(name, ty, pos)
        self.types[name] = ty

    def declare_type(self, name, ctors, pos):
        self.declare_global(name, TYPE, pos)
        self.data[name] = {}
        for ctor, field_types, at in ctors:
            ty = Var(name)
            for f in reversed(field_types):
                if f not in self.data:
                    raise ProofError("unknown data type " + f, at)
                ty = Arrow("_", Var(f), ty)
            self.declare_global(ctor, ty, at)
            self.data[name][ctor] = field_types
        if all(name in fs for fs in self.data[name].values()):
            raise ProofError("no value of %s could ever be built" % name, pos)

    def declare(self, word, name, params, declared, body, pos):
        scope = {}
        for p, ty, at in params:
            self.sort_of(ty, scope)
            scope = self.bind(scope, p, self.compute(ty), at)
        sort = self.sort_of(declared, scope)
        full = declared
        for p, ty, _ in reversed(params):
            full = Arrow(p, ty, full)
        if name in self.types:
            raise ProofError("'%s' is already in use" % name, pos)

        if word == "THEOREM":
            if sort != PROP:
                raise ProofError("a THEOREM must prove a statement", pos)
            title = "THEOREM %s%s" % (name, "".join(
                "  (%s : %s)" % (p, text(t)) for p, t, _ in params))
            self.prove(body, declared, scope, title)
            self.say("PROVED %s\n" % name)
        elif isinstance(body, Match):
            names = [p for p, _, _ in params]
            if body.name not in names or any(body.name in free_names(t)
                                             for _, t, _ in params):
                raise ProofError("MATCH one of the parameters, and no other "
                                 "parameter may depend on it", body.pos)
            if any(has_match(c.body) for c in body.cases):
                raise ProofError("in a DEF, use one MATCH; move another into "
                                 "its own DEF", body.pos)
            self.check(body, declared, scope)
        else:
            if word == "DEF" and has_match(body):
                raise ProofError("in a DEF, MATCH must be the whole body", body.pos)
            self.check(body, declared, scope)
        self.declare_global(name, full, pos)     # only NOW can it be used
        if word == "DEF":                        # theorems are never unfolded
            self.defs[name] = ([p for p, _, _ in params], body)


def run(source, log=print):
    """Check a whole file; return the checker and the names of its theorems."""
    checker, proved = Checker(log), []
    for kind, *rest in Parser(source).declarations():
        if kind == "TYPE":
            checker.declare_type(*rest)
        else:
            checker.declare(kind, *rest)
            if kind == "THEOREM":
                proved.append(rest[0])
    return checker, proved


def main(argv):
    files = [a for a in argv if a != "--quiet"]
    if len(files) != 1:
        print(__doc__)
        return 2
    try:
        with open(files[0], "rb") as f:
            source = f.read().decode("ascii")
        log = (lambda s: None) if "--quiet" in argv else print
        _, proved = run(source, log)
    except (OSError, UnicodeDecodeError) as e:
        print("ERROR (the file must be readable ASCII):", e)
        return 1
    except ProofError as e:
        line, col = e.pos
        print("\nERROR line %d, column %d: %s" % (line, col, e))
        print("    %s\n    %s^" % (source.split("\n")[line - 1], " " * (col - 1)))
        return 1
    except RecursionError:
        print("ERROR: expression nested too deeply")
        return 1
    print("OK: %d theorem(s) proved: %s" % (len(proved), ", ".join(proved)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))