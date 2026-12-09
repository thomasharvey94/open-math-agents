"""Ordered eigenvalue enclosures from retained products and a signed low-rank edit."""
from dataclasses import dataclass
import numpy as np
from scipy.linalg import eigh, qr


@dataclass(frozen=True)
class Enclosure:
    lower: np.ndarray
    upper: np.ndarray
    reduced_dimension: int
    roundoff_allowance: float


def enclose(Q, AQ, U, J, a, b, count=2):
    """Enclose the largest eigenvalues of A + U J U.T, in descending order.

    Q must have orthonormal columns; AQ is the true matrix product including
    Ritz residuals. On the orthogonal complement of Q the quadratic form of A
    must lie in [a,b] times the squared norm. Inputs are floating-point arrays;
    see README for the distinction between mathematical and numerical bounds.
    """
    Q,AQ,U,J = (np.asarray(x,dtype=float) for x in (Q,AQ,U,J))
    if Q.ndim != 2 or U.ndim != 2 or Q.shape != AQ.shape:
        raise ValueError("Q and AQ must have the same two-dimensional shape")
    n,r = Q.shape
    if U.shape[0] != n or J.shape != (U.shape[1],U.shape[1]):
        raise ValueError("edit dimensions must agree with Q")
    if not 1 <= count <= n or r > n or a>b:
        raise ValueError("invalid eigenvalue count, retained rank or complement bounds")
    if not all(np.isfinite(x).all() for x in (Q,AQ,U,J,a,b)):
        raise ValueError("all inputs must be finite")
    T = Q.T@AQ
    if not np.allclose(Q.T@Q,np.eye(r),rtol=0,atol=1e-10):
        raise ValueError("Q must have orthonormal columns")
    if not (np.allclose(T,T.T,rtol=0,atol=1e-10) and np.allclose(J,J.T,rtol=0,atol=1e-10)):
        raise ValueError("the retained block and edit must be symmetric")
    T = (T+T.T)/2
    F = AQ-Q@T
    cols = np.column_stack((Q,F,U))
    # Keep all economy-QR columns, including extra orthonormal columns in a
    # rank-deficient case. No rank threshold can discard a contributing mode.
    V = qr(cols,mode="economic")[0] if cols.shape[1] else np.empty((n,0))
    h = V.shape[1]
    q,f,u = V.T@Q,V.T@F,V.T@U
    common = q@T@q.T + f@q.T + q@f.T + u@J@u.T
    p = np.eye(h)-q@q.T

    def endpoint(t):
        small = common+t*p
        spectrum = eigh((small+small.T)/2,eigvals_only=True) if h else np.array([])
        other = np.full(min(count,n-h),t)
        return np.sort(np.concatenate((spectrum,other)))[-count:][::-1]

    # This is a reporting allowance for ordinary double precision, not an
    # interval-arithmetic proof of roundoff for arbitrary caller-supplied data.
    scale = max(1.,abs(a),abs(b),np.linalg.norm(common,"fro"))
    pad = 100*np.finfo(float).eps*max(1,n,h)*scale
    return Enclosure(endpoint(a)-pad,endpoint(b)+pad,h,pad)
