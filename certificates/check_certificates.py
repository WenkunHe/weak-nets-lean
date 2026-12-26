"""Independent check of the finite certificates for the lower bounds
eps_4 >= 4/9, eps_5 >= 2/5, eps_6 >= 5/14, eps_7 >= 149/450, eps_8 >= 11/36
and eps_9 >= 5/18, and of the integer tables for 10 <= k <= 20 and for k >= 22.

Usage: python check_certificates.py [certificates.json [certificates89.json]]

Only integers and the standard library are used. The file certificates.json has
the entries "4", "5", "6", "7", and certificates89.json has the entries "8", "9".

Entries "6" to "9". Each maps a sorted list of probe types to a tree. Types 0,1,2 are
V_0,V_1,V_2 and types 3,4,5 are E_0,E_1,E_2. A tree is
    ["leaf", [x_0, x_1, x_2], [[c, g], ...]]    or
    ["fork", j, s, t, left, right].
A choice c is a word of k digits. Its m-th digit is the arm chosen for probe m.
The arms are 0, 1, 2, and j is an arm. Probes are numbered from 0 in this file.
A row consists of one pair of loss labels per probe. The predicate 2m means "the first
label of probe m is not j", and 2m+1 means "the two labels of probe m differ". A fork
with s != t compares the predicates s and t. A fork with s = t = 2m decides the side of
probe m. The entries "8" and "9" are pairs [choices, tree], and the weights of a leaf
are a flat list i, g, i, g, ... in which i is an index into the list of choices.

Entry "4". Each of 15 sorted lists of four types is mapped to a pair [choices, tree].
Types 0,1,2 are V_i, types 3,4,5 are E_i, and type 6 is Z. A choice is a word of four
digits. A digit is the position of a halfplane in the list of options of the probe,
    V_i:  radial, H_i^+, H_i^-;      E_i:  radial at i+1, radial at i-1, both tails;
    Z:    H_0^+, H_0^-, H_1^+, H_1^-, H_2^+, H_2^-, and in the lists 0126 and 0346
          H_0^+, H_0^-, H_0^*, H_1^+, H_1^-, H_1^*, H_2^+, H_2^-, H_2^*.
The function "system" writes down linear inequalities (each form is >= 0) and
alternatives that hold if all listed choices lose more than 15n sites. Numbers of sites
are divided by n. The variable 1 is the excess of the smallest loss over 15, and the
variable 0 stands for the constant 1. A tree is
    {"r": m, ...}                     a leaf: multiply inequality r by m > 0 and add, or
    [a, child, child, ...]            a fork: one child for each part of alternative a.
At a leaf all coefficients of the sum must be <= 0, and the coefficient of the constant
or of the variable 1 must be negative. This contradicts the inequalities.

Entry "5". Each of 22 sorted lists of five types is mapped to a pair [choices, tree],
with the types of entry "4". A choice is a word of five digits. For V_i and E_h a digit is
the label of the option. For Z the digits 2j, 2j+1, 6+j stand for H_j^+, H_j^-, H_j^*.
The tracks 0,1,2 are the outer groups, and 3+2j, 4+2j are the halves of B_j. A tree is
    [0, [i, g, i, g, ...], [[e, b], ...]]   a leaf: weights g of choices, b of comparisons,
    [1, a, child, child, ...]               a fork: one child for each part of alternative a,
    [2, e, left, right]                     a comparison p_j <= p_(j-1) or p_j > p_(j-1), or
    [3]                                     an impossible leaf: some track has no rows left.
Here e is an index into the list of all pairs (probe of type Z, j), and the function
"alternatives5" lists the alternatives.

The tables for k >= 10 are part of this file. The function "triple" tests the two
conditions on (a, r, s), and "ten_to_twenty" and "from_twentytwo" test the other conditions.
"""
import json
import sys
from itertools import combinations, combinations_with_replacement, permutations, product

ARMS = (0, 1, 2)


def need(condition, message="invalid certificate"):
    if not condition:
        raise ValueError(message)


def is_nat(x):
    return type(x) is int and x >= 0


def up(j):
    return (j + 1) % 3


def down(j):
    return (j + 2) % 3


# Six to nine probes.

def pairs(kind, j):
    """Possible pairs of loss labels on arm j for one probe."""
    if kind == j:
        return [(j, j), (up(j), down(j)), (up(j), up(j)), (down(j), down(j))]
    if kind < 3:
        return [(j, j)]
    return sorted({(j, j), (kind - 3, kind - 3)})


def key_arm(kind):
    return kind if kind < 3 else up(kind - 3)


def root_rows(types, j):
    """Rows in which probes of equal type are sorted on their key arm."""
    equal = [m for m in range(len(types) - 1)
             if types[m] == types[m + 1] and key_arm(types[m]) == j]
    return [row for row in product(*(pairs(t, j) for t in types))
            if all(row[m][0] == j or row[m + 1][0] != j for m in equal)]


def kept(row, c):
    """Number of the two sites of a level that the choice c keeps."""
    return sum(all(p[sign] != a for p, a in zip(row, c)) for sign in (0, 1))


def holds(row, j, s):
    first, second = row[s // 2]
    return first != j if s % 2 == 0 else first != second


def check_tree(types, tree, u, v, stats, choices=None):
    k = len(types)
    rows = [root_rows(types, j) for j in ARMS]
    table = {}

    def score(c):
        """The numbers kept(row, c) for all rows of the three arms."""
        if c not in table:
            need(type(c) is str and len(c) == k and set(c) <= set("012"))
            digits = [int(a) for a in c]
            table[c] = [[kept(row, digits) for row in rows[j]] for j in ARMS]
        return table[c]

    def visit(node, active, depth):
        need(type(node) is list and node and node[0] in ("leaf", "fork"))
        if node[0] == "leaf":
            need(len(node) == 3)
            _, x, weights = node
            if choices is not None:
                need(type(weights) is list and len(weights) % 2 == 0)
                need(all(is_nat(i) and i < len(choices) for i in weights[::2]))
                weights = [[choices[i], g] for i, g in zip(weights[::2], weights[1::2])]
            need(type(x) is list and len(x) == 3 and all(map(is_nat, x)))
            need(all(type(w) is list and len(w) == 2 and is_nat(w[1]) for w in weights))
            total = sum(g for _, g in weights)
            need(total > 0 and u * total <= v * sum(x))
            columns = [(score(c), g) for c, g in weights]
            for j in ARMS:
                if x[j]:
                    for r in active[j]:
                        need(sum(g * col[j][r] for col, g in columns) >= x[j])
            stats["leaves"] += 1
            stats["depth"] = max(stats["depth"], depth)
            stats["weight"] = max(stats["weight"], max(g for _, g in weights))
            return
        need(len(node) == 6 and all(map(is_nat, node[1:4])))
        _, j, s, t, left, right = node
        need(j < 3 and max(s, t) < 2 * k and (s != t or s % 2 == 0))
        for child, a, b, side in ((left, s, t, up(j)), (right, t, s, down(j))):
            if s != t:
                rest = [r for r in active[j]
                        if not holds(rows[j][r], j, a) or holds(rows[j][r], j, b)]
            else:
                rest = [r for r in active[j] if rows[j][r][s // 2] != (side, side)]
            visit(child, [rest if i == j else active[i] for i in ARMS], depth + 1)

    visit(tree, [range(len(rows[j])) for j in ARMS], 0)


def three_arms(trees, k, u, v):
    lists = set(combinations_with_replacement(range(6), k))
    stats = dict(trees=0, single=0, leaves=0, depth=0, weight=0)
    for name, tree in trees.items():
        types = tuple(map(int, name))
        need(types in lists)
        choices = None
        if k >= 8:
            choices, tree = tree
        check_tree(types, tree, u, v, stats, choices)
        stats["trees"] += 1
        stats["single"] += tree[0] == "leaf"
    omitted = 0
    for types in lists:
        if any("".join(map(str, sorted(t // 3 * 3 + p[t % 3] for t in types))) in trees
               for p in permutations(ARMS)):
            continue
        # Without a type V_i one can keep arm i completely, which is 2N sites.
        need(k >= 8 and u <= 2 * v and any(i not in types for i in ARMS), "missing list")
        omitted += 1
    stats["settled without a tree"] = omitted
    print(f"k={k}: {len(lists)} lists of types, u/v = {u}/{v}, bound {u}/{6 * v}", stats)


# Four probes. A linear form is a dictionary {variable: coefficient}.

def form(*terms):
    """Sum of forms and integers."""
    out = {}
    for term in terms:
        for x, c in ({0: term} if type(term) is int else term).items():
            out[x] = out.get(x, 0) + c
    return {x: c for x, c in out.items() if c}


def neg(f):
    return {x: -c for x, c in f.items()}


def system(types, choices):
    """Inequalities and alternatives, see the paper."""
    rows, alternatives, count, known = [], [], 0, {}
    zero = {}

    def var(cap):
        """A new variable between 0 and cap."""
        nonlocal count
        count += 1
        x = {count: 1}
        rows.extend([x, form(cap, neg(x))])
        return x

    def either(*parts):
        alternatives.append(list(parts))

    def rank():
        """Sites of B_{i+1}, B_i, B_{i-1} with Y_i smaller than at the probe."""
        a, b, c = var(2), var(2), var(2)
        either([neg(b)], [form(a, -2)])
        either([neg(c)], [form(b, -2)])
        return a, b, c

    # An option is (tail lost on an arm, arm given up, other losses on arms,
    # prefix and suffix lost on the inner groups).
    def radial(i, x):
        return {i: form(7, neg(x))}, None, {}, {}

    def plus(i, r, fee):
        a, b, c = r
        return {}, down(i), {i: fee}, {up(i): (zero, a), i: (b, zero), down(i): (c, zero)}

    def minus(i, r, fee):
        a, b, c = r
        return {}, up(i), {i: fee}, {up(i): (form(2, neg(a)), zero),
                                     i: (zero, form(2, neg(b))),
                                     down(i): (zero, form(2, neg(c)))}

    var(12)                                              # the excess, variable 1
    menus = []
    for kind in types:
        i = kind % 3
        if kind < 3:
            d, e = var(6), var(1)                        # prefix of A_i, low and high part
            either([neg(d)], [form(e, -1)])
            a, b, c = r = rank()
            f, g = var(6), var(1)                        # those with Y_i < b
            rows.extend([form(d, neg(f)), form(e, neg(g))])
            either([neg(f)], [form(a, -2)])
            either([neg(b)], [form(f, neg(d))])
            either([neg(g)], [form(b, -1)])
            either([form(1, neg(b))], [form(g, neg(e))])
            either([neg(c)], [form(g, neg(e))])
            menus.append([radial(i, form(d, e)), plus(i, r, form(f, g)),
                          minus(i, r, form(d, e, neg(f), neg(g)))])
        elif kind < 6:
            x, y = var(7), var(7)
            menus.append([radial(up(i), x), radial(down(i), y),
                          ({}, i, {up(i): x, down(i): y},
                           {h: (form(2), zero) for h in ARMS})])
        else:
            r = [rank(), rank(), rank()]
            either(*[[neg(b), neg(c)] for _, b, c in r])
            menu = []
            for i in ARMS:
                menu += [plus(i, r[i], zero), minus(i, r[i], zero)]
                if types in ((0, 1, 2, 6), (0, 3, 4, 6)):
                    _, p, _ = r[i]
                    _, t, c = r[down(i)]
                    w = var(2)                           # at least p - t
                    rows.append(form(w, neg(p), t))
                    menu.append(({}, up(i), {}, {i: (zero, form(2, neg(w))),
                                                 down(i): (t, zero), up(i): (c, zero)}))
            menus.append(menu)

    def maximum(forms, cap):
        distinct = []
        for f in forms:
            if f and f not in distinct:
                distinct.append(f)
        if not distinct:
            return zero
        if len(distinct) == 1:
            return distinct[0]
        if {0: cap} in distinct:
            return form(cap)
        key = frozenset(tuple(sorted(f.items())) for f in distinct)
        if key not in known:
            m = known[key] = var(cap)
            rows.append(form(*distinct, neg(m)))
            rows.extend(form(m, neg(f)) for f in distinct)
            either(*[[form(f, neg(m))] for f in distinct])
        return known[key]

    for word in choices:
        cuts = [menu[int(a)] for menu, a in zip(menus, word)]
        given_up = {cut[1] for cut in cuts} - {None}
        loss = form(7 * len(given_up))
        for group in range(6):                           # A_0, A_1, A_2, B_0, B_1, B_2
            i = group % 3
            if group < 3:
                if i in given_up:
                    continue
                cap = 7
                total = form(maximum([cut[0][i] for cut in cuts if i in cut[0]], cap),
                             *[cut[2][i] for cut in cuts if i in cut[2]])
            else:
                cap = 2
                ends = [cut[3][i] for cut in cuts if i in cut[3]]
                total = form(*[maximum([pair[s] for pair in ends], cap) for s in (0, 1)])
            if total == {0: cap}:
                loss = form(loss, cap)
            elif total:
                lost = var(cap)                          # the smaller of total and cap
                rows.append(form(total, neg(lost)))
                loss = form(loss, lost)
        rows.append(form(loss, -15, {1: -1}))
    return rows, alternatives


def replay(rows, alternatives, tree, depth, stats):
    if type(tree) is dict:
        total = {}
        for index, m in tree.items():
            need(type(m) is int and m > 0 and index.isdigit() and int(index) < len(rows))
            for x, c in rows[int(index)].items():
                total[x] = total.get(x, 0) + m * c
        need(all(c <= 0 for c in total.values()))
        need(total.get(0, 0) < 0 or total.get(1, 0) < 0)
        stats["leaves"] += 1
        stats["depth"] = max(stats["depth"], depth)
        stats["multiplier"] = max(stats["multiplier"], *tree.values())
        return
    need(type(tree) is list and tree and is_nat(tree[0]) and tree[0] < len(alternatives))
    parts = alternatives[tree[0]]
    need(len(tree) == len(parts) + 1)
    for part, child in zip(parts, tree[1:]):
        replay(rows + part, alternatives, child, depth + 1, stats)


def direct(types):
    """The lists for which a choice is given in the text."""
    if 6 not in types:
        return any(i not in types for i in ARMS)
    return any(i + 3 not in types and all(t == i or t >= 3 for t in types) for i in ARMS)


def turn(types, r):
    return tuple(sorted(t if t == 6 else t // 3 * 3 + (t + r) % 3 for t in types))


def four_probes(entry):
    lists = set(combinations_with_replacement(range(7), 4))
    stats = dict(lists=0, choices=0, leaves=0, depth=0, multiplier=0)
    for name, (choices, tree) in entry.items():
        types = tuple(map(int, name))
        need(types in lists)
        long = types in ((0, 1, 2, 6), (0, 3, 4, 6))
        for word in choices:
            need(type(word) is str and len(word) == 4 and word.isdigit())
            need(all(int(a) < (3 if t < 6 else 9 if long else 6) for a, t in zip(word, types)))
        rows, alternatives = system(types, choices)
        replay(rows, alternatives, tree, 0, stats)
        stats["lists"] += 1
        stats["choices"] += len(choices)
    for types in lists:
        need(direct(types) or any("".join(map(str, turn(types, r))) in entry for r in ARMS),
             "missing list")
    print(f"k=4: {len(lists)} lists of types, bound 12/27", stats)


# Five probes. A row on a track is a list of one observation per probe.

TRACKS = range(9)


def half(j, late):
    return 3 + 2 * j + late


def group_of(track):
    return track if track < 3 else (track - 3) // 2


def observations(kind, track):
    """Labels for V_i and E_h (3: a pair with two labels), sets of low axes for Z."""
    if kind == 6:
        return [0] if track < 3 else list(range(8))
    if kind >= 3:
        return [kind - 3, track] if track < 3 and track != kind - 3 else [kind - 3]
    if track >= 3:
        return [down(kind), up(kind)]
    return [track] if track != kind else [track, down(track), up(track), 3]


def is_low(a, j):
    return (a >> j) & 1


def promised(kind, track, a, option, upper):
    """Is a site of the track promised by the option of a probe with observation a?"""
    if kind < 6:
        if a == 3:
            a = up(kind) if upper else down(kind)
        return a != option
    j = option - 6 if option >= 6 else option // 2
    plus_side = option < 6 and option % 2 == 0
    if track < 3:
        return track != (down(j) if plus_side else up(j))
    if option >= 6:
        return bool(is_low(a, j) or not is_low(a, down(j)))
    return is_low(a, j) == (0 if plus_side else 1)


def kept5(types, track, row, choice):
    return sum(all(promised(t, track, a, c, upper) for t, a, c in zip(types, row, choice))
               for upper in ((0, 1) if track < 3 else (0,)))


def alternatives5(types):
    """Each alternative is a list of parts. A part is a list of events that do not occur.
    An event (track, {probe: observations}) is the set of rows with these observations."""
    out, initial = [], [[] for _ in TRACKS]

    def event(track, m, test):
        return track, {m: frozenset(a for a in range(8) if test(a))}

    for m, kind in enumerate(types):
        for i in (ARMS if kind == 6 else [kind] if kind < 3 else []):
            def low(track, m=m, kind=kind, i=i):
                if kind == 6:
                    return event(track, m, lambda a: is_low(a, i))
                return event(track, m, lambda a: a in (3, down(i)))

            def high(track, m=m, kind=kind, i=i):
                if kind == 6:
                    return event(track, m, lambda a: not is_low(a, i))
                return event(track, m, lambda a: a in (3, up(i)))

            order = [half(up(i), 1), half(up(i), 0), half(i, 0)] + [i] * (kind < 3) + [
                half(i, 1), half(down(i), 0), half(down(i), 1)]
            for cut in range(1, len(order)):
                out.append([[high(x) for x in order[:cut]], [low(x) for x in order[cut:]]])
            for x in order:
                if x >= 3:
                    initial[x].append(high(x) if group_of(x) == up(i) else low(x))
        if kind == 6:
            out.append([[event(half(j, late), m, lambda a, i=i: is_low(a, i))
                         for j in (i, down(i)) for late in (0, 1)] for i in ARMS])
        elif kind < 3:
            out.append([[event(kind, m, lambda a: a == down(kind))],
                        [event(kind, m, lambda a: a == up(kind))]])
            initial[kind] += [event(kind, m, lambda a: a != kind), event(kind, m, lambda a: a == 3)]
        else:
            for x in ARMS:
                if x != kind - 3:
                    initial[x].append(event(x, m, lambda a, x=x: a != x))
    everything = frozenset(range(8))
    for x in TRACKS:
        for (_, first), (_, second) in combinations(initial[x], 2):
            (m, f), (l, s) = *first.items(), *second.items()
            if (m, f) == (l, s):
                continue

            def both(p, a, q, b):
                return (x, {p: a & b}) if p == q else (x, {p: a, q: b})
            out.append([[both(m, f, l, everything - s)], [both(m, everything - f, l, s)]])
    return out


def occurs(event, track, row):
    return event[0] == track and all(row[m] in allowed for m, allowed in event[1].items())


def direct5(types):
    if 6 not in types and any(i not in types for i in ARMS):
        return True
    for h in ARMS:
        relevant = [t for t in types if t == h + 3 or (t < 3 and t != h)]
        if not relevant or len(relevant) == 1 and (relevant[0] < 3 or 6 not in types):
            return True
    return False


def five_probes(entry):
    lists = set(combinations_with_replacement(range(7), 5))
    stats = dict(lists=0, choices=0, leaves=0, impossible=0, depth=0, weight=0)
    for name, (choices, tree) in entry.items():
        types = tuple(map(int, name))
        need(types in lists)
        for word in choices:
            need(type(word) is str and len(word) == 5 and word.isdigit())
            need(all(int(c) < (9 if t == 6 else 3) for c, t in zip(word, types)))
        words = [[int(c) for c in word] for word in choices]
        parts = alternatives5(types)
        tests = [(m, j) for m, t in enumerate(types) if t == 6 for j in ARMS]
        rows = [(x, row) for x in TRACKS for row in product(*(observations(t, x) for t in types))]
        table = {}

        def score(i):
            if i not in table:
                table[i] = [kept5(types, x, row, words[i]) for x, row in rows]
            return table[i]

        def difference(r, e):
            """These numbers add up to p_j - p_(j-1) over all sites."""
            (x, row), (m, j) = rows[r], tests[e]
            if x < 3:
                return 0
            return ((group_of(x) == j) - (group_of(x) == down(j))) * is_low(row[m], group_of(x))

        def visit(node, active, known, depth):
            need(type(node) is list and node and node[0] in (0, 1, 2, 3))
            stats["depth"] = max(stats["depth"], depth)
            if node[0] == 3:
                need(len({rows[r][0] for r in active}) < 9)
                stats["impossible"] += 1
            elif node[0] == 1:
                need(is_nat(node[1]) and node[1] < len(parts))
                need(len(node) == 2 + len(parts[node[1]]))
                for events, child in zip(parts[node[1]], node[2:]):
                    visit(child, [r for r in active if not any(occurs(e, *rows[r]) for e in events)],
                          known, depth + 1)
            elif node[0] == 2:
                need(len(node) == 4 and is_nat(node[1]) and node[1] < len(tests))
                need(node[1] not in known)
                visit(node[2], active, {**known, node[1]: False}, depth + 1)
                visit(node[3], active, {**known, node[1]: True}, depth + 1)
            else:
                need(len(node) == 3 and len(node[1]) % 2 == 0 and all(map(is_nat, node[1])))
                weights = list(zip(node[1][::2], node[1][1::2]))
                total = sum(g for _, g in weights)
                need(total > 0 and all(i < len(words) for i, _ in weights))
                for i, _ in weights:
                    for m, option in enumerate(words[i]):
                        need(option < 6 or known.get(tests.index((m, option - 6))) is True)
                need(all(is_nat(b) and known.get(e) is False for e, b in node[2]))
                least = {}
                for r in active:
                    value = sum(g * score(i)[r] for i, g in weights)
                    value += sum(b * difference(r, e) for e, b in node[2])
                    x = rows[r][0]
                    least[x] = min(least.get(x, value), value)
                need(len(least) == 9)
                need(sum((4 if x < 3 else 1) * v for x, v in least.items()) >= 12 * total)
                stats["leaves"] += 1
                stats["weight"] = max([stats["weight"]] + [g for _, g in weights])

        visit(tree, range(len(rows)), {}, 0)
        stats["lists"] += 1
        stats["choices"] += len(choices)
    for types in lists:
        need(direct5(types) or any("".join(map(str, turn(types, r))) in entry for r in ARMS),
             "missing list")
    print(f"k=5: {len(lists)} lists of types, bound 12/30", stats)


GRID = {
    (10, 15): (110000, [
        (2000000, 0, 1000000), (1109612, 207815, 145899), (851038, 150929, 61820),
        (720819, 129896, 30231), (662970, 170707, 6379), (627681, 155180, 2756),
        (599374, 142725, 300), (595572, 141057, 0), (595572, 141057, 0), (595572, 141057, 0)],
        [390001, 290351, 254826, 217936, 199538, 186261, 176289, 169084, 163357, 158619,
         154603, 151133, 148090, 145388, 142964]),
    (16, 20): (71000, [
        (2000000, 0, 1000000), (1072056, 137109, 181974), (785927, 96479, 79541),
        (642720, 103273, 36862), (570569, 111632, 18010), (522131, 97876, 11656),
        (488739, 88392, 7959), (463877, 122335, 443), (455429, 117536, 1), (455411, 117527, 0)],
        [429001, 334675, 297664, 263473, 245256, 232063, 221755, 208832, 200781, 194457,
         189215, 184747, 180865, 177441, 174384, 171638, 169139, 166861, 164766, 162827])}
STATED = {10: 2313, 11: 2179, 12: 2062, 13: 1959, 14: 1866, 15: 1784,
          16: 1709, 17: 1641, 18: 1578, 19: 1521, 20: 1469}
G = 10 ** 12
# Two certificates (b, t, [(a, r, m, e) for s = 1, 2, ...], weights) with L = 10^6.
LARGE = [
    (55000, 300000, [
        (905000, 96748, 133820, 119433), (719259, 76491, 73677, 38735), (673485, 81768, 58937, 22301),
        (569322, 88642, 30584, 10131), (506250, 81125, 18973, 5536), (462471, 71494, 13186, 2975),
        (430306, 64603, 9522, 1400), (415000, 96971, 3504, 0), (399444, 91056, 2360, 0),
        (387000, 85580, 1624, 0), (376818, 81100, 1080, 0), (368333, 77367, 666, 0),
        (361154, 74208, 344, 0), (355000, 71500, 88, 0), (352782, 70525, 0, 0)],
        [1000000, 368330, 0, 20286] + [0] * 21),
    (60000, 450000, [
        (835000, 90108, 105280, 79613), (705757, 85256, 64464, 11223), (705757, 86439, 64169, 10927),
        (595591, 104801, 30347, 3010), (529487, 91077, 19151, 198), (493333, 82400, 14245, 0),
        (457143, 73714, 9988, 0), (430000, 67200, 7225, 0), (415556, 98667, 1539, 0),
        (404000, 93120, 904, 0), (394545, 88582, 435, 0), (386667, 84800, 78, 0), (384853, 83930, 0, 0)],
        [0, 76671, 295963, 216333, 200722, 170257, 147120, 128298, 112470, 96275, 82858, 71276, 61294,
         52558, 44914, 38268, 32666, 27925, 23882, 20425, 17467, 14935, 12770, 10917, 64364])]

def triple(L, b, a, r, s):
    need(min(L, b) > 0 and min(a, r, s) >= 0 and a <= 32 * b, "bad triple")
    for d in range(32):
        need(max(a - b * d, 0) ** 2 * 2 ** d <= 4 * L * (r + 2 ** d * s), "bad triple")


def ten_to_twenty(L=10 ** 6):
    for (first, last), (b, rows, w) in GRID.items():
        need(len(w) == last and min(w) >= 0)
        for j in range(last + 1):
            a, r, s = rows[min(j, len(rows) - 1)]
            triple(L, b, a, r, s)
            gain = sum(w[p - 1] // (j - p + 1) for p in range(1, j + 1))
            need(a + gain >= L + r + (j + 1) * s, "row condition fails")
        for k in range(first, last + 1):
            W = L + k * b + sum(w[:k])
            need(STATED[k] * W < 10 ** 4 * L, "stated bound too large")
            print(f"k={k}: W={W}, 10^6/W={L / W:.6f}, stated 0.{STATED[k]}")


def signed(L, b, t, a, r, m, e):
    """The four conditions on (a, r, m, e)."""
    need(0 < t < L and e >= 0)
    triple(L, b, a, r, m)
    for d in range(32):
        S = max(a - b * (d + 1), 0)
        W = max(2 * S - t, 0)
        H = r + 2 ** d * (m + e)
        need(2 ** d * S ** 2 <= 2 * (L + t) * H and 2 ** d * W ** 2 <= 8 * (L - t) * H, "bad quadruple")
        need(2 ** d * (4 * S ** 2 + W ** 2) <= 16 * L * H, "bad quadruple")


def price(k, L=10 ** 6):
    top = min(k, 24)
    W = sum(w[p] * (L + b * (k - p)) for b, _, _, w in LARGE for p in range(top + 1))
    return W + (sum(t * w[24] for _, t, _, w in LARGE) if k >= 24 else 0)


def from_twentytwo(L=10 ** 6):
    rates = []
    for b, t, table, w in LARGE:
        for q in table:
            signed(L, b, t, *q)
        need(table[-1][2] == 0 and len(w) == 25 and min(w) >= 0)
        rates.append([L] + [a - r - s * m - e for s, (a, r, m, e) in enumerate(table, 1)])
        need(min(rates[-1]) == rates[-1][-1])
    for j in range(24):
        need(sum(w[p] * g[min(j - p, len(g) - 1)] for g, (_, _, _, w) in zip(rates, LARGE)
                 for p in range(j + 1)) >= G, "covering condition fails")
    need(sum(g[-1] * sum(w) for g, (_, _, _, w) in zip(rates, LARGE)) >= G)
    for p in range(24):
        need(sum(t * w[p] for _, t, _, w in LARGE) <= sum((L - t) * w[p + 1] for _, t, _, w in LARGE),
             "transfer condition fails")
    for k in (22, 23, 24):
        need(4 * price(k) < (k + 5) * G)
        print(f"k={k}: W={price(k)}, G/W={G / price(k):.6f}, 4/(k+5)={4 / (k + 5):.6f}")
    # For k >= 24 the number W is linear in k, so two values determine it.
    for k in (24, 25):
        need(price(k) == 20000 * (9880578 * k + 124805829))
    need(4 * 20000 * 9880578 < G)
    print("k>=24: 50000000/(9880578k+124805829), larger than 4/(k+5)")


def distinct_keys(items):
    need(len(items) == len(dict(items)), "duplicate key")
    return dict(items)


def load(path):
    with open(path) as source:
        return json.load(source, object_pairs_hook=distinct_keys)


BOUNDS = {6: (15, 7), 7: (149, 75), 8: (11, 6), 9: (5, 3)}


def main(small="certificates.json", large="certificates89.json"):
    data = load(small)
    need(set(data) == {"4", "5", "6", "7"})
    four_probes(data["4"])
    five_probes(data["5"])
    for k in (6, 7):
        three_arms(data[str(k)], k, *BOUNDS[k])
    data = load(large)
    need(set(data) == {"8", "9"})
    for k in (8, 9):
        three_arms(data[str(k)], k, *BOUNDS[k])
    ten_to_twenty()
    from_twentytwo()


if __name__ == "__main__":
    main(*sys.argv[1:])
