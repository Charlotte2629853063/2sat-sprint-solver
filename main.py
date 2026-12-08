# 2-SAT batch solver: one iterative Tarjan SCC pass per instance.
#
# Each clause (a or b) becomes two implication edges, not-a -> b and
# not-b -> a, on a graph with one node per literal: variable v maps to
# node 2*(v-1) for not-v and 2*(v-1)+1 for v, so negation is node ^ 1.
# The formula is unsatisfiable exactly when some variable shares a
# strongly connected component with its negation. Tarjan pops components
# in reverse topological order; the moment a popped component holds both
# x and not-x the instance is UNSAT and the pass stops. The search is
# iterative with explicit stacks, so implication chains thousands of
# literals long never touch the recursion limit. Tautologies (a or not-a)
# add only self-loops and are skipped. Input integers are parsed in one
# C-speed pass and consumed in place, instance by instance.
#
# The program reads the single case file in /input and writes one SAT or
# UNSAT line per instance to the matching file in /output.

import os


def solve(n, nums, start, m):
    g = [[] for _ in range(2 * n)]
    end = start + 2 * m
    for i in range(start, end, 2):
        a = nums[i]
        b = nums[i + 1]
        if a == -b:
            continue
        ta = 2 * (a - 1) + 1 if a > 0 else 2 * (-a - 1)
        tb = 2 * (b - 1) + 1 if b > 0 else 2 * (-b - 1)
        g[ta ^ 1].append(tb)
        g[tb ^ 1].append(ta)
    size = 2 * n
    index = [-1] * size
    low = [0] * size
    onstack = bytearray(size)
    comp = [-1] * size
    stack = []
    sappend = stack.append
    spop = stack.pop
    counter = 0
    comp_id = 0
    for root in range(size):
        if index[root] != -1:
            continue
        work_v = [root]
        work_i = [0]
        wv_append = work_v.append
        wi_append = work_i.append
        while work_v:
            v = work_v[-1]
            pi = work_i[-1]
            if pi == 0:
                index[v] = low[v] = counter
                counter += 1
                sappend(v)
                onstack[v] = 1
            gv = g[v]
            glen = len(gv)
            lv = low[v]
            descended = False
            while pi < glen:
                w = gv[pi]
                pi += 1
                iw = index[w]
                if iw == -1:
                    work_i[-1] = pi
                    wv_append(w)
                    wi_append(0)
                    descended = True
                    break
                if onstack[w] and iw < lv:
                    lv = iw
            low[v] = lv
            if descended:
                continue
            work_v.pop()
            work_i.pop()
            if work_v:
                p = work_v[-1]
                if lv < low[p]:
                    low[p] = lv
            if lv == index[v]:
                while True:
                    w = spop()
                    onstack[w] = 0
                    comp[w] = comp_id
                    if comp[w ^ 1] == comp_id:
                        return False
                    if w == v:
                        break
                comp_id += 1
    return True


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    name = [f for f in os.listdir(in_dir) if f.endswith(".in")][0]
    with open(os.path.join(in_dir, name), "rb") as f:
        data = f.read()
    nums = list(map(int, data.split()))
    out = []
    pos = 1
    for _ in range(nums[0]):
        n = nums[pos]
        m = nums[pos + 1]
        pos += 2
        out.append("SAT" if solve(n, nums, pos, m) else "UNSAT")
        pos += 2 * m
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, f"{name[:-3]}.out"), "w") as f:
        f.write("\n".join(out) + "\n")


main()
