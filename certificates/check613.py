"""Exact check of the finite certificate for eps_4 <= 6/13.

Usage: python check613.py [certificate613.json]

Only integers and the standard library are used. The terms are those of the
subsection "The finite check" of the paper.

The file maps each of the regions "R1", ..., "R4" to 330 entries, one for every
word s_0 <= ... <= s_6 with letters 0, ..., 4. An entry is a tree, that is, a list
whose members have one of the two forms
    [w, z, b, t, m, U]       a dual: w and z have seven entries, b has five, t is an
                             integer, m has five entries, and U is a list of sets of
                             labels, written as strings of digits;
    ["split", i, j, T, T']   a split: T is a tree for the case f(y_i) > y_j, and T'
                             is a tree for the case f(y_i) <= y_j.

A marking h is stored as the graph on 1, ..., 6 with the edges ij for which
h(0,i,j) = 1. There are 2^15 graphs, and sets of graphs are integers with 2^15 bits.
"""
import json
import sys
from itertools import combinations, combinations_with_replacement

LABELS = range(7)
SUBSETS = range(128)

# The two inequalities of each region in addition to 3u <= 5, u + p <= 5 and
# 2u + q <= 5, in the form (coefficients of u, p, q, right side), and the cut.
REGIONS = {
    "R1": (3, (0, 4, 0, 3), (0, 0, 0, 0)),
    "R2": (1, (0, -4, 0, -3), (0, 2, 0, 5)),
    "R3": (1, (0, -2, 0, -5), (0, 0, 2, 3)),
    "R4": (1, (0, -2, 0, -5), (0, 0, -2, -3)),
}
COMMON = ((3, 0, 0, 5), (1, 1, 0, 5), (2, 0, 1, 5))

# The marked six-lists on which the function g of region R4 equals 1. A marking is
# given by the pairs ij with h(0,i,j) = 1.
G = {
    (0, 0, 1, 2, 3, 3): ("12 23 25 35 45", "12 13 25 34 45", "12 13 24 35 45",
                         "12 23 24 34 45", "12 25 34 45", "12 24 35 45"),
    (0, 0, 1, 1, 3, 3): ("12 13 24 35 45", "12 13 25 34 45"),
}

ANCHOR_SETS = [{i, (i + 1) % 5} for i in range(5)]
ANCHOR_SETS += [{i, (i + 1) % 5, (i + 2) % 5} for i in range(5)]


def need(condition, message):
    if not condition:
        raise SystemExit("INVALID: " + message)


# ---------------------------------------------------------------- markings

EDGES = list(combinations(range(1, 7), 2))
ALL = (1 << (1 << 15)) - 1


def column(k):
    """The set of all graphs that contain edge number k."""
    block = ((1 << (1 << k)) - 1) << (1 << k)
    width = 1 << (k + 1)
    while width < 1 << 15:
        block |= block << width
        width *= 2
    return block


EDGE = {}
for k, (i, j) in enumerate(EDGES):
    EDGE[i, j] = column(k)
for j in range(1, 7):
    EDGE[0, j] = 0
ODD = {(i, j, k): EDGE[i, j] ^ EDGE[i, k] ^ EDGE[j, k] for i, j, k in combinations(LABELS, 3)}


def odd_in(u):
    """The markings with an odd triple in the set u of labels."""
    total = 0
    for triple in combinations(sorted(u), 3):
        total |= ODD[triple]
    return total


ODD_IN = {frozenset(u): odd_in(u) for r in range(8) for u in combinations(LABELS, r)}


def required(region, word):
    """The markings with h(0,1,2) h(2,3,4) h(4,5,6) + sum_i g(face i) = 1."""
    total = ODD[0, 1, 2] & ODD[2, 3, 4] & ODD[4, 5, 6]
    if region != "R4":
        return total
    for i in LABELS:
        face = [j for j in LABELS if j != i]
        for code in G.get(tuple(word[j] for j in face), ()):
            pairs = {(int(e[0]), int(e[1])) for e in code.split()}
            match = ALL
            for a, b in combinations(range(1, 6), 2):
                odd = ODD[face[0], face[a], face[b]]
                match &= odd if (a, b) in pairs else ALL ^ odd
            total ^= match
    return total


# ---------------------------------------------------------------- incidences

def patterns(cut, word):
    """All pairs (a, c) that satisfy (P1) and (P2). The set c is a bit mask."""
    result = []
    for a in ANCHOR_SETS:
        for c in SUBSETS:
            good = True
            for value in range(5):
                row = [(cut + value) % 5 in a]
                row += [bool(c >> j & 1) for j in LABELS if word[j] == value]
                row += [(cut + value + 1) % 5 in a]
                good &= sum(p != q for p, q in zip(row, row[1:])) <= 1
            if good:
                result.append((a, c))
    return result


def restrict(cut, word, pairs, i, j, before):
    """The pairs that satisfy (P3). The case f(y_i) <= y_j is called before."""
    result = []
    for a, c in pairs:
        left, right = (cut + word[i]) % 5 in a, (cut + word[i] + 1) % 5 in a
        value = right != before
        if left == right or bool(c >> i & 1) == value or bool(c >> j & 1) == value:
            result.append((a, c))
    return result


FREE = {}


def largest(w, forbidden):
    """For every c the largest w-weight of a subset of c that contains no member of U."""
    if forbidden not in FREE:
        masks = [sum(1 << j for j in u) for u in forbidden]
        FREE[forbidden] = [all(x & m != m for m in masks) for x in SUBSETS]
    best = [sum(w[j] for j in LABELS if x >> j & 1) if ok else -1
            for x, ok in enumerate(FREE[forbidden])]
    for j in LABELS:
        for x in SUBSETS:
            if x >> j & 1 and best[x ^ 1 << j] > best[x]:
                best[x] = best[x ^ 1 << j]
    return best


def check_dual(region, word, pairs, dual):
    w, z, b, t, m, forbidden = dual
    cut, first, second = REGIONS[region]
    need(len(w) == len(z) == 7 and len(b) == len(m) == 5, "format")
    need(all(type(v) is int for v in w + z + b + m + [t]), "integers")
    need(min(w + z + b + m) >= 0 and sum(w) > 0, "signs")
    # (D1): the pointwise inequality
    forbidden = tuple(sorted(tuple(sorted(int(j) for j in u)) for u in forbidden))
    need(all(set(u) <= set(LABELS) and len(u) >= 3 for u in forbidden), "forbidden sets")
    best = largest(w, forbidden)
    need(best[0] == 0, "empty set")
    caps = [sum(z[j] for j in LABELS if c >> j & 1) for c in SUBSETS]
    for a, c in pairs:
        need(best[c] <= caps[c] + sum(b[i] for i in a) + t, "pointwise inequality")
    # (D2): the bound for the masses, by the multipliers m
    def lengths(i):
        return sum(z[j] for j in LABELS if (cut + word[j] + 3) % 5 == i)
    cost = [sum(b) - sum(z), b[1] - lengths(1), b[3] - lengths(3),
            30 * sum(w) - 40 * sum(z) - 25 * sum(b) - 65 * t]
    rows = COMMON + (first, second)
    combination = [sum(v * row[k] for v, row in zip(m, rows)) for k in range(4)]
    need(all(cost[k] <= combination[k] for k in range(3)), "mass coefficients")
    need(combination[3] <= cost[3], "mass bound")
    # the markings that are excluded
    result = ALL
    for u in forbidden:
        result &= ODD_IN[frozenset(u)]
    return result


def excluded(region, word, pairs, tree, count):
    total = 0
    for item in tree:
        if item[0] == "split":
            _, i, j, after, before = item
            need(0 <= i < j <= 6 and word[i] < word[j], "split")
            count[1] += 1
            cut = REGIONS[region][0]
            total |= (excluded(region, word, restrict(cut, word, pairs, i, j, False), after, count)
                      & excluded(region, word, restrict(cut, word, pairs, i, j, True), before, count))
        else:
            count[0] += 1
            total |= check_dual(region, word, pairs, item)
    return total


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "certificate613.json"
    with open(path) as handle:
        data = json.load(handle)
    need(set(data) == set(REGIONS), "regions")
    words = list(combinations_with_replacement(range(5), 7))
    need(len(words) == 330, "number of words")
    for region in REGIONS:
        need(set(data[region]) == {"".join(map(str, w)) for w in words}, "words")
        count = [0, 0]
        for word in words:
            goal = required(region, word)
            pairs = patterns(REGIONS[region][0], word)
            found = excluded(region, word, pairs, data[region]["".join(map(str, word))], count)
            need(goal & ~found == 0, "a marking is not excluded: %s %s" % (region, word))
        print("%s: 330 words, %d duals, %d splits: valid" % (region, count[0], count[1]))
    print("All checks passed.")


if __name__ == "__main__":
    main()
