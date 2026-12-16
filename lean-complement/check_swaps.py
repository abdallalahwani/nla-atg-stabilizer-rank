"""Small, independent tests of the even-mask matrix identities. Requires NumPy.
Does not test an ATG inequality and is not part of the Lean proof.
"""
from itertools import combinations
import numpy as np

I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], complex)
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1., -1.])
kron = np.kron


def multiply(ops, one, op=np.matmul):
    out = one
    for u in ops:
        out = op(out, u)
    return out


def case(m):
    q = m // 2
    one = np.eye(2**q, dtype=complex)
    unit = kron(one, one)
    gammas = [multiply([Z]*i + [p] + [I]*(q-i-1), np.ones((1, 1)), kron)
              for i in range(q) for p in (X, Y)]
    doubles = [kron(g, g) for g in gammas]
    count = 0
    largest = 0.

    def test(a, b):
        nonlocal largest
        dist = np.max(np.abs(a - b))
        if not dist < 1.e-11:
            raise RuntimeError((m, J, dist))
        largest = max(largest, float(dist))

    def pauli(A):
        return (1j**(len(A)*(len(A)-1)//2)) * multiply((gammas[i] for i in A), one)

    for w in range(0, m+1, 2):
        for J in combinations(range(m), w):
            count += 1
            qs = [pauli(A) for t in range(w+1) for A in combinations(J, t)]
            swap = sum(kron(p, p) for p in qs) / (2**(w//2))
            test(swap @ swap, unit)
            test(swap.conj().T, swap)
            for j, g in enumerate(gammas):
                if j in J:
                    test(swap @ kron(g, one) @ swap, kron(one, g))
                else:
                    # The residual factor after removing Q_J commutes with the selected algebra.
                    a = kron(pauli(J) @ g, one)
                    test(swap @ a, a @ swap)
            left = multiply((((1+1j)*unit + (1-1j)*doubles[j])/2 for j in J), unit)
            p = kron(pauli(J), one)
            right = (1j**(w//2)) * ((1-1j)*swap + (1+1j)*p @ swap @ p)/2
            test(left, right)
            # A Pauli controlled at the two A endpoints relocates past the swap up to sign.
            for j in J:
                for k in J:
                    a, e = gammas[j], gammas[k]
                    u = kron(a, one)
                    test(kron(a @ e, a @ e) @ swap,
                         (1 if j == k else -1) * u @ kron(e, e) @ swap @ u)
    print(f'm={m}, even masks tested={count}, max entrywise residual={largest:.3g}')


if __name__ == '__main__':
    for size in (2, 4, 6):
        case(size)
