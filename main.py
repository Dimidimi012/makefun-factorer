import os
import sys
from _heapq import heapify, heappop, heappush
from itertools import islice


SMALL_WEIGHT_LIMIT = 5
DENSE_DUPLICATE_FACTOR = 4


def run_zero(adj, hubs, n):
    seen = [False] * n
    stack = []
    count = 0

    for h in hubs:
        if not seen[h]:
            seen[h] = True
            stack.append(h)
            count += 1

    while stack:
        u = stack.pop()
        for v, weight in adj[u]:
            if not seen[v]:
                seen[v] = True
                stack.append(v)
                count += 1

    return count, 0


def run_buckets(adj, hubs, n, max_weight):
    dist = [5_000_000_000] * n
    width = max_weight + 1
    buckets = [[] for _ in range(width)]
    first = buckets[0]
    pending = 0

    for h in hubs:
        if dist[h] != 0:
            dist[h] = 0
            first.append(h)
            pending += 1

    current = 0
    index = 0
    count = 0
    total = 0

    while pending:
        bucket = buckets[index]

        # Zero-weight relaxations can append to this same bucket.
        while bucket:
            u = bucket.pop()
            pending -= 1
            if dist[u] != current:
                continue

            count += 1
            total += current

            for v, weight in adj[u]:
                nd = current + weight
                if nd < dist[v]:
                    dist[v] = nd
                    buckets[(index + weight) % width].append(v)
                    pending += 1

        current += 1
        index += 1
        if index == width:
            index = 0

    return count, total


def run_heap(adj, hubs, n):
    dist = [5_000_000_000] * n
    shift = (n - 1).bit_length()
    mask = (1 << shift) - 1
    heap = []

    for h in hubs:
        if dist[h] != 0:
            dist[h] = 0
            heap.append(h)
    heapify(heap)

    push = heappush
    pop = heappop
    count = 0
    total = 0

    while heap:
        item = pop(heap)
        u = item & mask
        d = item >> shift
        if d != dist[u]:
            continue

        count += 1
        total += d

        for v, weight in adj[u]:
            nd = d + weight
            if nd < dist[v]:
                dist[v] = nd
                push(heap, (nd << shift) | v)

    return count, total


def solve(data):
    values = map(int, data.split())
    tests = next(values, 0)
    out = []

    for _ in range(tests):
        n = next(values)
        m = next(values)
        s = next(values)
        hubs = list(islice(values, s))

        if m == 0:
            out.append(f"{len(set(hubs))} 0")
            continue

        edge_values = islice(values, 3 * m)
        max_weight = 0

        if m >= DENSE_DUPLICATE_FACTOR * n * n:
            missing = 1_000_001
            adj = [[missing] * n for _ in range(n)]

            for u, v, weight in zip(
                edge_values, edge_values, edge_values
            ):
                row = adj[u]
                if weight < row[v]:
                    row[v] = weight

            # Replace each matrix row with its compact adjacency list.
            for u, row in enumerate(adj):
                edges = []
                for v, weight in enumerate(row):
                    if weight != missing and v != u:
                        edges.append((v, weight))
                        if weight > max_weight:
                            max_weight = weight
                adj[u] = edges
        else:
            adj = [[] for _ in range(n)]

            for u, v, weight in zip(
                edge_values, edge_values, edge_values
            ):
                adj[u].append((v, weight))
                if weight > max_weight:
                    max_weight = weight

        if max_weight == 0:
            count, total = run_zero(adj, hubs, n)
        elif max_weight <= SMALL_WEIGHT_LIMIT:
            count, total = run_buckets(adj, hubs, n, max_weight)
        else:
            count, total = run_heap(adj, hubs, n)

        out.append(f"{count} {total}")

    return "\n".join(out) + ("\n" if out else "")


def main():
    try:
        names = sorted(
            name for name in os.listdir("/input")
            if name.endswith(".in")
        )
    except OSError:
        names = []

    name = names[0] if names else None
    if name is not None:
        try:
            with open("/input/" + name, "rb") as stream:
                data = stream.read()
        except OSError:
            name = None
            data = sys.stdin.buffer.read()
    else:
        data = sys.stdin.buffer.read()

    text = solve(data)

    if name is not None:
        try:
            os.makedirs("/output", exist_ok=True)
            with open(
                "/output/" + name[:-3] + ".out", "w"
            ) as stream:
                stream.write(text)
            return
        except OSError:
            pass

    sys.stdout.write(text)


if __name__ == "__main__":
    main()
