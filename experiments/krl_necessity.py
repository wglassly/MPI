"""Finite cross-check of K/R/L optima. Run with assertions enabled."""
from itertools import product


def work(depth, share):
    paid = 0
    for _ in range(depth):
        paid = 1 + (paid if share else 2 * paid)
    return paid


def serve(depth, q, share, learn):
    """At each delivery, compare discarding with installing for the suffix."""
    cold = 0
    for left in range(q):
        tail = min(cold, 1 + left) if learn else cold
        cold = work(depth, share) + 1 + tail
    return cold


def truth(n, q, tags, prepare, share, learn):
    """Enumerate arbitrary nonuniform profiles. Sum over the uniform tag."""
    choices = range(n + 1) if prepare else [0]
    return min(tags * sum(work(a, share) for a in profile) +
               sum(serve(n - a, q, share, learn) for a in profile)
               for profile in product(choices, repeat=tags))


def reduced(n, q, tags, prepare, share, learn):
    def price(a):
        first = a if share else 2**a - 1
        rest = n - a if share else 2**(n - a) - 1
        return tags * first + q + (min(q * rest, rest + 1) if learn else q * rest)
    return min((price(a), a) for a in range(n + 1 if prepare else 1))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = 0
    for n, q, tags in product(range(5), range(2, 6), range(1, 5)):
        for k, r, l in product((False, True), repeat=3):
            v, _ = reduced(n, q, tags, k, r, l)
            assert truth(n, q, tags, k, r, l) == tags * v
            if tags >= 2 and r and l and n:
                assert v == n + q + 1
            count += 1
    for n in range(4, 129):
        tags = n * n
        def cost(k, r, l):
            return (1 if k else tags) + reduced(n, n, tags, k, r, l)[0]
        bills = cost(1, 1, 1), cost(0, 1, 1), cost(1, 0, 1), cost(1, 1, 0)
        assert bills[0] == 2*n + 2 and bills[1] == (n+1)**2
        assert bills[2] >= bills[3] == n*n + n + 1
        assert reduced(n, n, tags, True, True, False)[0] - reduced(
            n, n, 1, True, True, False)[0] == n*(n-1)
        if n == 16:
            assert bills == (34, 289, 7953, 273)
            assert reduced(n, n, tags, True, False, True)[1] == 4
        if n % 2 == 0:
            assert (n-4)//2 * bills[0] < min(bills[1:])
    print("PASS", count, "profile comparisons and 125 deletion and timing checks")


if __name__ == "__main__":
    main()
