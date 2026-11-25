"""Writes `MumiTests/Grid.lean`: blocks that combine the features of one, each under `mumi_spec`.

    python scripts/grid.py            every pair of features together at least once
    python scripts/grid.py 3 OUT      every triple, to the file OUT

What a block fails is marked in MARKS, by the block's name: the mark is written into its `mumi_spec`.
"""
import itertools
import random
import sys

AXES = {
    "mode": ["none", "upper", "lower"],
    "index": ["none", "nat", "carrier", "ctor"],
    "nest": ["none", "list", "optlist", "prod", "fun"],
    # `free`: a constructor with a datum its conclusion does not name
    "prop": ["none", "beside", "field", "free"],
    "eq": ["no", "eq"],
    "param": ["no", "param"],
    "bind": ["written", "auto"],
}
KEYS = list(AXES)

# the options a block's `mumi_spec` has, by its name; "SKIP: reason" leaves it out
MARKS = {
    "upper_o_optlist_field_eq_param_written":
        "(simp := [M.rec_node, M.casesOn_node]) (xfail := [axioms])",
    "o_carrier_list_o_eq_auto":
        "(xfail := [ctors, injEq, inject, sizeOf, ctorIdx, matching, equations, rec, recOn, casesOn])",
    "lower_nat_prod_free_param_auto":
        "(xfail := [rec, recOn, casesOn])",
    "upper_carrier_fun_field_auto":
        "(xfail := [axioms])",
    "o_ctor_fun_free_eq_param_written":
        "(xfail := [ctors, injEq, inject, sizeOf, ctorIdx, matching, equations, rec, recOn, casesOn])",
    "o_nat_optlist_beside_auto":
        "(simp := [M.casesOn_node]) (xfail := [rec, recOn, casesOn])",
    "lower_o_list_o_param_written":
        "(simp := [M.rec_node, M.casesOn_node])",
    "upper_carrier_prod_beside_eq_param_written":
        "(xfail := [axioms])",
    "upper_nat_o_o_eq_param_written":
        "(xfail := [axioms])",
    "lower_carrier_o_free_eq_auto":
        "(xfail := [rec, recOn, casesOn])",
    "upper_ctor_list_field_param_auto":
        "(simp := [M.rec_node, M.casesOn_node]) (xfail := [equations, axioms])",
    "lower_ctor_optlist_o_param_auto":
        "(simp := [M.rec_node, M.casesOn_node])",
    "upper_o_fun_free_eq_written":
        "(xfail := [rec, recOn, casesOn, axioms])",
    "lower_carrier_optlist_free_eq_auto":
        "SKIP: an equation over a nesting, beside a proposition whose constructor has a datum its conclusion does not name, is not declared",
    "o_nat_list_beside_param_written":
        "(simp := [M.casesOn_node]) (xfail := [rec, recOn, casesOn])",
    "upper_carrier_list_free_param_auto":
        "(simp := [M.casesOn_node]) (xfail := [sizeOf, equations, rec, recOn, casesOn])",
    "upper_carrier_fun_beside_eq_auto":
        "(xfail := [rec, recOn, casesOn, axioms])",
}


def sensible(c):
    # binders can only be left out where there is an index to bind
    return not (c["index"] == "none" and c["bind"] == "auto")


def cover(t):
    rng = random.Random(0)
    allc = [dict(zip(KEYS, v)) for v in itertools.product(*AXES.values())]
    allc = [c for c in allc if sensible(c)]
    tuples = lambda c: {tuple((k, c[k]) for k in ks) for ks in itertools.combinations(KEYS, t)}
    left = set().union(*(tuples(c) for c in allc))
    rng.shuffle(allc)
    out = []
    while left:
        best = max(allc, key=lambda c: len(tuples(c) & left))
        out.append(best)
        left -= tuples(best)
    return out


def name(c):
    return "_".join(v for v in (c[k] for k in KEYS) if v not in ("no",)).replace("none_", "o_")


def block(c):
    idx, dec, par, auto = c["index"], c["mode"] != "none", c["param"] == "param", c["bind"] == "auto"
    u = "Type u" if par else "Type"
    p = " (α : Type u)" if par else ""
    a = " α" if par else ""
    at = lambda i: ("M" + a + (" " + i if i else ""))
    # the index a constructor is at, how it binds it, and a pattern for that
    if idx == "none":
        arrow, i, bnd, pat, ipat, args, iarg = "", "", "", "", "", "", ""
    elif idx == "nat":
        arrow, i = "Nat → ", "n"
        bnd, pat = ("", "") if auto else (" {n : Nat}", "")
        ipat, args, iarg = "_, ", "", "_ "
    else:
        arrow, i = f"Ctx{a} → ", "c"
        bnd, pat = ("", "") if auto else (f" (c : Ctx{a})", " c")
        ipat, args, iarg = "_, ", pat, "_ "
    paren = f"({at(i)})" if (i or a) else "M"
    fields, fpat = "", ""
    if c["eq"] == "eq":
        fields += " (h : x = y)"
        fpat += " h"
    nest = {"none": None, "list": f"List {paren}", "optlist": f"Option (List {paren})",
            "prod": f"{paren} × {paren}", "fun": f"Nat → {at(i)}"}[c["nest"]]
    if nest:
        fields += f" (ns : {nest})"
        fpat += " ns"
    pr = lambda x: f"P{a} {i + ' ' if i else ''}{x}"
    if c["prop"] == "field":
        fields += f" (p : {pr('x')})"
        fpat += " p"
    el = lambda x: f"El{a} {i + ' ' if i else ''}{x}"
    elr = lambda x: f"El{a} {iarg}{x}"
    out = ["mutual"] if (dec or idx in ("carrier", "ctor") or c["prop"] != "none") else []
    if idx in ("carrier", "ctor"):
        out += [f"inductive Ctx{p} : {u} where", f"  | nil : Ctx{a}",
                f"  | ext (c : Ctx{a}) (x : M{a} c) : Ctx{a}"]
    out.append(f"inductive M{p} : {arrow}{u} where")
    cs, dcs = [], []
    if par:
        ilf = {"": "", "n": " 0", "c": " c"}[i]
        b0 = "" if idx in ("none", "nat") else bnd
        # an auto-bound index nothing else names is bound by the conclusion
        cs.append(f"  | leaf{b0} (i : α) : M{a}{ilf}")
        dcs.append((f".leaf{pat if i == 'c' else ''} i", "α"))
    if idx == "none":
        cs.append(f"  | base : {at('')}")
    elif idx == "nat":
        cs.append(f"  | base : M{a} 0")
    else:
        cs.append(f"  | base{bnd} : M{a} c")
    dcs.append((f".base{pat if i == 'c' else ''}", "PUnit" if par else "Nat"))
    res = {"": at(""), "n": f"M{a} (n + 1)", "c": at("c")}[i]
    cs.append(f"  | node{bnd} (x y : {at(i)}){fields} : {res}")
    dcs.append((f".node{pat} x y{fpat}", elr("x")))
    if idx == "ctor":
        cs.append(f"  | wk{bnd} (x y : M{a} c) : M{a} (.ext c x)")
        dcs.append((f".wk{pat} x y", elr("y")))
    if dec:
        cs.append(f"  | pi{bnd} (x : {at(i)}) (f : {el('x')} → {at(i)}) : {at(i)}")
        dcs.append((f".pi{pat} x f", f"(z : {elr('x')}) → {elr('(f z)')}"))
    out += cs
    if c["prop"] != "none":
        out.append(f"inductive P{p} : {'(' + i + ' : ' + arrow[:-3].strip() + ') → ' if i else ''}{at(i)} → Prop where")
        b0 = {"": "", "n": "", "c": bnd}[i]
        i0 = {"": "", "n": "0 ", "c": "c "}[i]
        out.append(f"  | base{b0} : P{a} {i0}{'(.base c)' if i == 'c' and not auto else '.base'}")
        bx = {"": "", "n": " (n : Nat)", "c": f" (c : Ctx{a})"}[i]
        if c["prop"] == "free":
            out.append(f"  | any{bx} (x y : {at(i)}) (p : {pr('x')}) : {pr('y')}")
        else:
            out.append(f"  | again{bx} (x : {at(i)}) (p : {pr('x')}) : {pr('x')}")
    if dec:
        sig = {"": f"{at('')} → {u}", "n": f"(n : Nat) → {at('n')} → {u}", "c": f"(c : Ctx{a}) → {at('c')} → {u}"}[i]
        out.append(f"def El{p} : {sig}")
        out += [f"  | {ipat}{l} => {r}" for l, r in dcs]
    if out[0] == "mutual":
        out.append("end")
    return out


def write(t, path):
    lines = ["import MumiTests.Spec.Harness", "", "/-!", "# Features of a block, combined", "",
             "Written by `scripts/grid.py`, not by hand: every " + {2: "two", 3: "three"}[t] +
             " of the features it lists are together in", "some block here.", "-/", "",
             "namespace MumiTests.Grid", "universe u", ""]
    n = 0
    for c in cover(t):
        nm = name(c)
        m = MARKS.get(nm, "")
        if m.startswith("SKIP"):
            lines += [f"-- {nm}: {m[6:]}", ""]
            continue
        n += 1
        lines.append(f"namespace {nm}")
        if c["mode"] != "none":
            lines.append(f"set_option mumi.mahlo {'true' if c['mode'] == 'lower' else 'false'}")
        if c["mode"] == "lower":
            lines.append("set_option maxRecDepth 8000")
        lines.append("mumi_spec" + (" " + m if m else ""))
        lines += block(c)
        lines += [f"end {nm}", ""]
    lines.append("end MumiTests.Grid")
    open(path, "w", encoding="utf8", newline="\n").write("\n".join(lines) + "\n")
    print(n, "blocks")


if __name__ == "__main__":
    t = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    write(t, sys.argv[2] if len(sys.argv) > 2 else "MumiTests/Grid.lean")
