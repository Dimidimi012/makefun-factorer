import os
import sys
from heapq import heappush, heappop


def solve(data):
    nums = list(map(int, data.split()))
    if not nums:
        return ""
    pos = 1
    out = []
    for _ in range(nums[0]):
        n, m, s = nums[pos], nums[pos + 1], nums[pos + 2]
        pos += 3
        hubs = nums[pos:pos + s]
        pos += s
        adj = [[] for _ in range(n)]
        end = pos + 3 * m
        while pos < end:
            adj[nums[pos]].append((nums[pos + 2], nums[pos + 1]))
            pos += 3
        dist = [-1] * n
        heap = []
        for h in hubs:
            if dist[h] < 0:
                dist[h] = 0
                heap.append((0, h))
        push = heappush
        pop = heappop
        while heap:
            d, u = pop(heap)
            if d != dist[u]:
                continue
            for w, v in adj[u]:
                nd = d + w
                dv = dist[v]
                if dv < 0 or nd < dv:
                    dist[v] = nd
                    push(heap, (nd, v))
        count = 0
        total = 0
        for d in dist:
            if d >= 0:
                count += 1
                total += d
        out.append(f"{count} {total}")
    return "\n".join(out) + "\n"


def main():
    try:
        names = [x for x in os.listdir("/input") if x.endswith(".in")]
    except OSError:
        names = []
    if names:
        with open("/input/" + names[0], "rb") as f:
            text = solve(f.read())
        os.makedirs("/output", exist_ok=True)
        with open("/output/" + names[0][:-3] + ".out", "w") as f:
            f.write(text)
    else:
        sys.stdout.write(solve(sys.stdin.buffer.read()))


if __name__ == "__main__":
    main()
