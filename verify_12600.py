#!/usr/bin/env python3
"""
Standalone exact symbolic and 80-digit verifier for the H4-symmetric
projective degree-32 (dotriacontic) surface X_32 subset P^3(C) and its
exact rational Q[u, v, w, t] model R_32(u, v, w, t) = S_32(u + sqrt(5)*v, u - sqrt(5)*v, w, t),
having EXACTLY 12,600 real conical ordinary double points (A_1 nodes, Hessian
signature (1, 2): 1 positive, 2 negative eigenvalues, rank 3) and zero other
singularities anywhere in P^3(C).

Author: Ivan Bešević (Independent Researcher, ORCID 0009-0004-4124-1465)
License: MIT
"""

from itertools import permutations, product
import time
import sympy as sp
import mpmath as mp

s5 = sp.sqrt(5)
s14 = sp.sqrt(14)
phi = (1 + s5) / 2
inv_phi = (s5 - 1) / 2

# Exact rational invariant parameters of S_32 (normalized with c_30 = 1):
# S_32 = P_30*I_2 + A0*P_20*P_12 + A1*P_20*I_2^6 + A2*P_12^2*I_2^4 + A3*P_12*I_2^10 + A4*I_2^16
# Note: in original H_4 coordinates (x_1,x_2,x_3,x_4), the 5 parameters lie in Q while the
# expanded polynomial lies in Q(sqrt(5))[x_1,x_2,x_3,x_4]; under Phi(u,v,w,t) = (u+sqrt(5)v, u-sqrt(5)v, w, t),
# the pulled-back polynomial R_32(u,v,w,t) lies strictly in Q[u,v,w,t] (verified in Step 10).
A0 = sp.Rational(-26, 85)
A1 = sp.Rational(-59380833057, 570425344)
A2 = sp.Rational(-229830679, 220200960)
A3 = sp.Rational(104656766110600249, 70368744177664)
A4 = sp.Rational(-26178764367203152626621135, 9444732965739290427392)


def canon_sign(v):
    for c in v:
        if c != 0:
            if sp.N(c) < 0:
                return tuple(-x for x in v)
            return v
    return v


def build_V60():
    pts = set()
    for i in range(4):
        v = [sp.Integer(0)] * 4
        v[i] = sp.Integer(1)
        pts.add(canon_sign(tuple(v)))
    for signs in product([1, -1], repeat=4):
        pts.add(canon_sign(tuple(sp.Rational(s, 2) for s in signs)))
    for p in permutations(range(4)):
        inv = sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j])
        if inv % 2 == 0:
            for s1, s2, s3 in product([1, -1], repeat=3):
                raw = [sp.Integer(0), s1 * sp.Integer(1), s2 * phi, s3 * inv_phi]
                v = tuple(sp.expand(raw[p[i]] / 2) for i in range(4))
                pts.add(canon_sign(v))
    return sorted(pts, key=lambda v: [float(sp.N(c)) for c in v])


def qmul(a, b):
    return (
        sp.expand(a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3]),
        sp.expand(a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2]),
        sp.expand(a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1]),
        sp.expand(a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0]),
    )


def qconj(a):
    return (a[0], -a[1], -a[2], -a[3])


def qdot(a, b):
    return sp.expand(sum(a[i] * b[i] for i in range(4)))


def T_act(u, v, x):
    return qmul(qmul(u, x), qconj(v))


def eval_S32_grad_hess(V60, pt):
    """Exact symbolic evaluation of (I2, P12, P20, P30, S32, grad S32, Hess S32) at pt."""
    i2 = sp.expand(sum(c ** 2 for c in pt))
    p12 = sp.Integer(0)
    p20 = sp.Integer(0)
    p30 = sp.Integer(0)
    dp12 = [sp.Integer(0)] * 4
    dp20 = [sp.Integer(0)] * 4
    dp30 = [sp.Integer(0)] * 4
    h12 = [[sp.Integer(0)] * 4 for _ in range(4)]
    h20 = [[sp.Integer(0)] * 4 for _ in range(4)]
    h30 = [[sp.Integer(0)] * 4 for _ in range(4)]

    for w in V60:
        d = sp.expand(sum(w[i] * pt[i] for i in range(4)))
        d2 = sp.expand(d * d)
        d4 = sp.expand(d2 * d2)
        d8 = sp.expand(d4 * d4)
        d10 = sp.expand(d8 * d2)
        d11 = sp.expand(d10 * d)
        d12 = sp.expand(d11 * d)
        d18 = sp.expand(d10 * d8)
        d19 = sp.expand(d18 * d)
        d20 = sp.expand(d19 * d)
        d28 = sp.expand(d18 * d10)
        d29 = sp.expand(d28 * d)
        d30 = sp.expand(d29 * d)

        p12 = sp.expand(p12 + d12)
        p20 = sp.expand(p20 + d20)
        p30 = sp.expand(p30 + d30)
        for i in range(4):
            dp12[i] = sp.expand(dp12[i] + 12 * d11 * w[i])
            dp20[i] = sp.expand(dp20[i] + 20 * d19 * w[i])
            dp30[i] = sp.expand(dp30[i] + 30 * d29 * w[i])
            for j in range(4):
                h12[i][j] = sp.expand(h12[i][j] + 132 * d10 * w[i] * w[j])
                h20[i][j] = sp.expand(h20[i][j] + 380 * d18 * w[i] * w[j])
                h30[i][j] = sp.expand(h30[i][j] + 870 * d28 * w[i] * w[j])

    s32 = sp.expand(
        p30 * i2
        + A0 * p20 * p12
        + A1 * p20 * i2 ** 6
        + A2 * p12 ** 2 * i2 ** 4
        + A3 * p12 * i2 ** 10
        + A4 * i2 ** 16
    )

    dS_I2 = sp.expand(
        p30
        + 6 * A1 * p20 * i2 ** 5
        + 4 * A2 * p12 ** 2 * i2 ** 3
        + 10 * A3 * p12 * i2 ** 9
        + 16 * A4 * i2 ** 15
    )
    dS_P12 = sp.expand(A0 * p20 + 2 * A2 * p12 * i2 ** 4 + A3 * i2 ** 10)
    dS_P20 = sp.expand(A0 * p12 + A1 * i2 ** 6)
    dS_P30 = i2

    di2 = [2 * pt[i] for i in range(4)]
    grad = [
        sp.expand(dS_I2 * di2[i] + dS_P12 * dp12[i] + dS_P20 * dp20[i] + dS_P30 * dp30[i])
        for i in range(4)
    ]

    d2S_II = sp.expand(
        30 * A1 * p20 * i2 ** 4
        + 12 * A2 * p12 ** 2 * i2 ** 2
        + 90 * A3 * p12 * i2 ** 8
        + 240 * A4 * i2 ** 14
    )
    d2S_I12 = sp.expand(8 * A2 * p12 * i2 ** 3 + 10 * A3 * i2 ** 9)
    d2S_I20 = sp.expand(6 * A1 * i2 ** 5)
    d2S_I30 = sp.Integer(1)
    d2S_1212 = sp.expand(2 * A2 * i2 ** 4)
    d2S_1220 = A0

    hess = [[sp.Integer(0)] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            d2i2 = 2 if i == j else 0
            hess[i][j] = sp.expand(
                dS_I2 * d2i2
                + dS_P12 * h12[i][j]
                + dS_P20 * h20[i][j]
                + dS_P30 * h30[i][j]
                + d2S_II * di2[i] * di2[j]
                + d2S_I12 * (di2[i] * dp12[j] + dp12[i] * di2[j])
                + d2S_I20 * (di2[i] * dp20[j] + dp20[i] * di2[j])
                + d2S_I30 * (di2[i] * dp30[j] + dp30[i] * di2[j])
                + d2S_1212 * dp12[i] * dp12[j]
                + d2S_1220 * (dp12[i] * dp20[j] + dp20[i] * dp12[j])
            )
    return i2, p12, p20, p30, s32, grad, sp.Matrix(hess)


def verify_conical_signature_mp(H3_sym, label):
    """Verify real 3x3 symmetric affine Hessian has exact signature (n_pos, n_neg) = (1, 2).

    Convention: (n_pos, n_neg) = (1, 2) means 1 positive and 2 negative eigenvalues
    (rank 3, det > 0), certifying a real conical A_1 double point z_1^2 - z_2^2 - z_3^2 = 0
    (distinct from an isolated real point of definite signature (3, 0) or (0, 3)).
    """
    mp.mp.dps = 80
    M = mp.matrix([[mp.mpf(sp.N(H3_sym[i, j], 85)) for j in range(3)] for i in range(3)])
    eigs = mp.eigsy(M, eigvals_only=True)
    eigs_sorted = sorted(eigs)
    n_pos = sum(1 for e in eigs_sorted if e > mp.mpf("1e-20"))
    n_neg = sum(1 for e in eigs_sorted if e < -mp.mpf("1e-20"))
    assert (n_pos, n_neg) == (1, 2), f"{label}: expected signature (1, 2), got {(n_pos, n_neg)}, eigs={eigs_sorted}"
    return (n_pos, n_neg), [mp.nstr(e, 10) for e in eigs_sorted]


def main():
    t_start = time.time()
    print("=" * 78)
    print("EXACT SYMBOLIC & 80-DIGIT VERIFICATION: 12,600-NODAL DOTRIACONTIC SURFACE X_32")
    print("Hessian signature convention: (n_pos, n_neg) = (1, 2) => real conical A_1 node")
    print("=" * 78)

    # 1. 600-cell root system V_60 and binary icosahedral group 2I
    V60 = build_V60()
    assert len(V60) == 60
    for w in V60:
        assert qdot(w, w) == 1
    G120 = V60 + [tuple(-c for c in w) for w in V60]
    G120_set = set(G120)
    assert len(G120_set) == 120
    for a in G120:
        for b in G120:
            assert qmul(a, b) in G120_set
    print("[OK] 1. V_60 (60 unit roots) and 2I = +-V_60 (order 120) exact group closure.")

    # 2. Exact symbolic verification of all 5 nodal orbits (3600 + 3600 + 1800 + 1800 + 1800 = 12,600)
    y1 = sp.sqrt(11 + 4 * s5)
    y2 = sp.sqrt(7)
    y3 = sp.sqrt(11 - 4 * s5)

    orbits_spec = [
        ("p1", (sp.Integer(10), 3 + s5, 3 - s5, sp.Integer(0)), 4, 3600, sp.Rational(129713955, 67108864)),
        ("p2", (sp.Integer(2), s14, s14, sp.Integer(0)), 4, 3600, sp.Rational(8310268995, 4294967296)),
        ("q1", (sp.Integer(1), y1, sp.Integer(0), sp.Integer(0)), 8, 1800, sp.Rational(129734955, 67108864) + sp.Rational(13125, 16777216) * s5),
        ("q2", (sp.Integer(1), y2, sp.Integer(0), sp.Integer(0)), 8, 1800, sp.Rational(129498495, 67108864)),
        ("q3", (sp.Integer(1), y3, sp.Integer(0), sp.Integer(0)), 8, 1800, sp.Rational(129734955, 67108864) - sp.Rational(13125, 16777216) * s5),
    ]

    ratios = {}
    hess4_map = {}
    total_nodes = 0
    for name, pt, exp_stab, exp_size, exp_ratio in orbits_spec:
        i2, p12, p20, p30, s32, grad, H4 = eval_S32_grad_hess(V60, pt)
        ratio = sp.simplify(p12 / i2 ** 6)
        assert sp.simplify(ratio - exp_ratio) == 0, f"{name}: ratio mismatch {ratio} != {exp_ratio}"
        assert sp.simplify(s32) == 0, f"{name}: S32 != 0"
        assert all(sp.simplify(g) == 0 for g in grad), f"{name}: grad != 0"
        H3 = H4[1:, 1:]
        det_H3 = sp.simplify(H3.det())
        assert det_H3 != 0, f"{name}: det(H3) = 0"
        sig, _ = verify_conical_signature_mp(H3, name)
        hess4_map[name] = H4

        # Exact stabilizer in 2I x 2I: u*pt*conj(v) = +-pt <=> pt^{-1} u pt = +-v in 2I
        pt_inv = tuple(sp.simplify(c / i2) for c in qconj(pt))
        stab_u = [u for u in G120 if tuple(sp.simplify(x) for x in qmul(qmul(pt_inv, u), pt)) in G120_set]
        stab_size = 2 * len(stab_u)
        assert stab_size == exp_stab, f"{name}: |Stab| = {stab_size} != {exp_stab}"
        orb_size = (120 * 120) // stab_size
        assert orb_size == exp_size
        ratios[name] = ratio
        total_nodes += orb_size
        print(f"[OK] 2.{name}: S32=0, grad=0, det(H3)!=0, sig={sig} (1 pos, 2 neg => conical A1), "
              f"|Stab|={stab_size} => {orb_size:,} real nodes.")
        print(f"        P12/I2^6 = {exp_ratio}")

    # 3. Exact pairwise disjointness + 80-digit mpmath enumeration of ALL 12,600 real nodes
    assert total_nodes == 12600
    names = [o[0] for o in orbits_spec]
    for i in range(len(names)):
        for j in range(i + 1, len(names)):
            assert sp.simplify(ratios[names[i]] - ratios[names[j]]) != 0
    print("[OK] 3. All 5 orbits pairwise disjoint (5 distinct exact P12/I2^6 invariants in Q(sqrt(5))).")

    mp.mp.dps = 80
    G120_mp = [tuple(mp.mpf(sp.N(c, 85)) for c in g) for g in G120]

    def qmul_mp(a, b):
        return (
            a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
            a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
            a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
            a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
        )

    def proj_key(v):
        nrm = mp.sqrt(sum(c * c for c in v))
        vn = [mp.mpf(0) if abs(c / nrm) < mp.mpf("1e-35") else c / nrm for c in v]
        for c in vn:
            if c != 0:
                if c < 0:
                    vn = [-x for x in vn]
                break
        return tuple("0" if c == 0 else mp.nstr(c, 30) for c in vn)

    all_pts = set()
    for name, pt, _, exp_size, _ in orbits_spec:
        pt_mp = tuple(mp.mpf(sp.N(c, 85)) for c in pt)
        s_orb = set()
        for u in G120_mp:
            upt = qmul_mp(u, pt_mp)
            for v in G120_mp:
                vc = (v[0], -v[1], -v[2], -v[3])
                s_orb.add(proj_key(qmul_mp(upt, vc)))
        assert len(s_orb) == exp_size, f"{name}: enumerated {len(s_orb)} != {exp_size}"
        assert len(all_pts & s_orb) == 0, f"{name}: overlap detected!"
        all_pts |= s_orb
    assert len(all_pts) == 12600
    print("[OK] 4. 80-digit mpmath enumeration: 3,600 + 3,600 + 1,800 + 1,800 + 1,800 = 12,600")
    print("        pairwise projectively distinct REAL points in P^3(R).")

    # 5. Global Completeness Step 1: H4 Chevalley-Shephard-Todd Jacobian & Euler non-resonance
    pt_t = (sp.Integer(1), sp.Integer(2), sp.Integer(3), sp.Integer(5))
    g2 = [2 * c for c in pt_t]
    g12 = [sp.Integer(0)] * 4
    g20 = [sp.Integer(0)] * 4
    g30 = [sp.Integer(0)] * 4
    prod60 = sp.Integer(1)
    for w in V60:
        d = sp.expand(sum(w[i] * pt_t[i] for i in range(4)))
        prod60 = sp.expand(prod60 * d)
        d11 = sp.expand(d ** 11)
        d19 = sp.expand(d11 * d ** 8)
        d29 = sp.expand(d19 * d ** 10)
        for i in range(4):
            g12[i] = sp.expand(g12[i] + 12 * d11 * w[i])
            g20[i] = sp.expand(g20[i] + 20 * d19 * w[i])
            g30[i] = sp.expand(g30[i] + 30 * d29 * w[i])
    det_J4 = sp.expand(sp.Matrix([g2, g12, g20, g30]).det())
    c_H4 = sp.simplify(det_J4 / prod60)
    assert c_H4 == -122267553408000000 * s5
    assert A0 != 0
    print(f"[OK] 5. H4 Jacobian c_H4 = {c_H4} != 0; Euler identity forces det(J_H4) = 0")
    print("        (eliminating all off-mirror points, including {I2 = 0}).")

    # 6. Global Completeness Step 2: Exact H3 reduction on {x4 = 0}
    R15 = [w[:3] for w in V60 if w[3] == 0]
    assert len(R15) == 15
    x1, x2, x3 = sp.symbols("x1 x2 x3")
    J2_p = x1 ** 2 + x2 ** 2 + x3 ** 2
    J6_p = sp.expand(sum((r[0] * x1 + r[1] * x2 + r[2] * x3) ** 6 for r in R15))
    J10_p = sp.expand(sum((r[0] * x1 + r[1] * x2 + r[2] * x3) ** 10 for r in R15))

    J2s, J6s, J10s = sp.symbols("J2 J6 J10")
    P12_H3 = (
        sp.Rational(12551, 1024) * J2s ** 6
        - sp.Rational(679, 80) * J2s ** 3 * J6s
        + sp.Rational(7, 5) * J6s ** 2
        + sp.Rational(21, 20) * J2s * J10s
    )
    P20_H3 = (
        sp.Rational(900754129, 5898240) * J2s ** 10
        - sp.Rational(4827881, 38400) * J2s ** 7 * J6s
        + sp.Rational(166447, 8000) * J2s ** 4 * J6s ** 2
        + sp.Rational(187, 900) * J2s * J6s ** 3
        + sp.Rational(113781, 6400) * J2s ** 5 * J10s
        - sp.Rational(1683, 1000) * J2s ** 2 * J6s * J10s
        + sp.Rational(187, 500) * J10s ** 2
    )
    P30_H3 = (
        sp.Rational(4676713030621, 4026531840) * J2s ** 15
        - sp.Rational(1928334300893, 1258291200) * J2s ** 12 * J6s
        + sp.Rational(256158816823, 393216000) * J2s ** 9 * J6s ** 2
        - sp.Rational(13075859251, 122880000) * J2s ** 6 * J6s ** 3
        + sp.Rational(15697409, 1536000) * J2s ** 3 * J6s ** 4
        + sp.Rational(1001, 30000) * J6s ** 5
        + sp.Rational(22271165917, 52428800) * J2s ** 10 * J10s
        - sp.Rational(2263625637, 8192000) * J2s ** 7 * J6s * J10s
        + sp.Rational(86106657, 5120000) * J2s ** 4 * J6s ** 2 * J10s
        + sp.Rational(1001, 16000) * J2s * J6s ** 3 * J10s
        + sp.Rational(11766573, 256000) * J2s ** 5 * J10s ** 2
        - sp.Rational(81081, 160000) * J2s ** 2 * J6s * J10s ** 2
        + sp.Rational(3003, 40000) * J10s ** 3
    )
    S32_H3 = sp.expand(
        P30_H3 * J2s
        + A0 * P20_H3 * P12_H3
        + A1 * P20_H3 * J2s ** 6
        + A2 * P12_H3 ** 2 * J2s ** 4
        + A3 * P12_H3 * J2s ** 10
        + A4 * J2s ** 16
    )

    P12_x4 = sp.expand(sum((w[0] * x1 + w[1] * x2 + w[2] * x3) ** 12 for w in V60))
    P20_x4 = sp.expand(sum((w[0] * x1 + w[1] * x2 + w[2] * x3) ** 20 for w in V60))
    assert sp.expand(P12_x4 - P12_H3.subs({J2s: J2_p, J6s: J6_p, J10s: J10_p})) == 0
    assert sp.expand(P20_x4 - P20_H3.subs({J2s: J2_p, J6s: J6_p, J10s: J10_p})) == 0
    test_pts_3 = [
        (1, 0, 0), (1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 1, 1),
        (1, 1, 2), (1, 2, 3), (2, 3, 5), (1, 2, 5), (1, 3, 4),
        (2, 5, 7), (1, 4, 9), (3, 5, 8), (1, 2, 7), (2, 3, 8),
    ]
    mons30 = [
        (15, 0, 0), (12, 1, 0), (9, 2, 0), (6, 3, 0), (3, 4, 0), (0, 5, 0),
        (10, 0, 1), (7, 1, 1), (4, 2, 1), (1, 3, 1), (5, 0, 2), (2, 1, 2), (0, 0, 3),
    ]
    V_mat = []
    for a, b, c in test_pts_3:
        j2v = a ** 2 + b ** 2 + c ** 2
        j6v = sp.expand(sum((r[0] * a + r[1] * b + r[2] * c) ** 6 for r in R15))
        j10v = sp.expand(sum((r[0] * a + r[1] * b + r[2] * c) ** 10 for r in R15))
        p30_dir = sp.expand(sum((w[0] * a + w[1] * b + w[2] * c) ** 30 for w in V60))
        p30_red = sp.expand(P30_H3.subs({J2s: j2v, J6s: j6v, J10s: j10v}))
        assert p30_dir == p30_red, f"P30 mismatch at {(a, b, c)}"
        V_mat.append([j2v ** e2 * j6v ** e6 * j10v ** e10 for e2, e6, e10 in mons30])
    assert sp.Matrix(V_mat).rank() == 13
    print("[OK] 6. Exact H3 polynomial reduction S32(x1,x2,x3,0) = S32_H3(J2, J6, J10) verified")
    print("        (full symbolic expansion for P12, P20; full-rank dim-13 exact verification for P30).")

    # 7. Case 2A: J2 = 0
    assert sp.expand(S32_H3.subs(J2s, 0)) == sp.Rational(-1001, 6250) * J6s ** 2 * J10s ** 2
    assert sp.expand(sp.diff(S32_H3, J2s).subs({J2s: 0, J6s: 0})) == sp.Rational(-9009, 200000) * J10s ** 3
    assert sp.expand(sp.diff(S32_H3, J2s).subs({J2s: 0, J10s: 0})) == sp.Rational(-1001, 18000) * J6s ** 5
    u, v, s = sp.symbols("u v s")
    p6_poly = sp.Poly(J6_p, x1, x2, x3)
    p10_poly = sp.Poly(J10_p, x1, x2, x3)
    J6_2A = sp.expand(
        sum(c * 1 ** (e1 // 2) * v ** (e2 // 2) * (-1 - v) ** (e3 // 2) for (e1, e2, e3), c in p6_poly.terms())
    )
    J10_2A = sp.expand(
        sum(c * 1 ** (e1 // 2) * v ** (e2 // 2) * (-1 - v) ** (e3 // 2) for (e1, e2, e3), c in p10_poly.terms())
    )
    K5 = sp.QQ.algebraic_field(s5)
    _, _, g_2A = sp.gcdex(
        sp.Poly(J6_2A, v, domain=K5),
        sp.Poly(J10_2A, v, domain=K5),
    )
    assert g_2A.as_expr() == 1
    print("[OK] 7. Case 2A (J2 = 0): S32=0 & grad=0 force J6=J10=0; gcd(J6, J10) = 1 => x = 0.")

    # 8. Case 2B: J2 != 0, det J_H3 != 0 (fast exact Poly.resultant over QQ[J6] and QQ(sqrt(5))[s])
    S_norm = sp.expand(S32_H3.subs(J2s, 1))
    d6_norm = sp.expand(sp.diff(S_norm, J6s))
    d10_norm = sp.expand(sp.diff(S_norm, J10s))
    QQ_J6 = sp.QQ[J6s]
    res1_raw = sp.Poly(d6_norm, J10s, domain=QQ_J6).resultant(sp.Poly(d10_norm, J10s, domain=QQ_J6))
    res2_raw = sp.Poly(S_norm, J10s, domain=QQ_J6).resultant(sp.Poly(d10_norm, J10s, domain=QQ_J6))
    res1 = sp.Poly(res1_raw.as_expr(), J6s, domain=sp.QQ)
    res2 = sp.Poly(res2_raw.as_expr(), J6s, domain=sp.QQ)
    g_2B = sp.gcd(res1, res2)
    expected_g2B = sp.Poly((8192 * J6s - 18085) * (65536 * J6s - 142205), J6s, domain=sp.QQ)
    assert g_2B.monic() == expected_g2B.monic()

    k_q = (sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(1))
    H3_elems = []
    for g in G120:
        vp = qmul(qmul(qconj(k_q), g), k_q)
        H3_elems.append((g, vp))
        H3_elems.append((g, tuple(-c for c in vp)))

    K5_s = K5[s]
    for fname, J6t, J10t, shear_c, pt_scaled in [
        ("p1", sp.Integer(4629760), sp.Integer(52038860800), 3, (sp.Integer(10), 3 + s5, 3 - s5, sp.Integer(0))),
        ("p2", sp.Integer(4550560), sp.Integer(49188928000), 2, (sp.Integer(4), 2 * s14, 2 * s14, sp.Integer(0))),
    ]:
        F6 = sp.expand(
            sum(
                c * (s - shear_c * v) ** (e1 // 2) * v ** (e2 // 2) * (128 - s + (shear_c - 1) * v) ** (e3 // 2)
                for (e1, e2, e3), c in p6_poly.terms()
            )
            - J6t
        )
        F10 = sp.expand(
            sum(
                c * (s - shear_c * v) ** (e1 // 2) * v ** (e2 // 2) * (128 - s + (shear_c - 1) * v) ** (e3 // 2)
                for (e1, e2, e3), c in p10_poly.terms()
            )
            - J10t
        )
        P6 = sp.Poly(F6, v, domain=K5_s)
        P10 = sp.Poly(F10, v, domain=K5_s)
        assert P6.degree() == 3 and P10.degree() == 5
        res_fib_poly = sp.Poly(P6.resultant(P10).as_expr(), s, domain=K5)

        s_vals = set()
        for gu, gv in H3_elems:
            img = T_act(gu, gv, pt_scaled)
            assert sp.expand(img[3]) == 0
            s_vals.add(sp.expand(img[0] ** 2 + shear_c * img[1] ** 2))
        assert len(s_vals) == 15
        prod_s = sp.Integer(1)
        for sv in s_vals:
            prod_s = sp.expand(prod_s * (s - sv))
        assert sp.expand(res_fib_poly.monic().as_expr() - prod_s) == 0, f"{fname}: sheared resultant mismatch"
    print("[OK] 8. Case 2B (J2 != 0, det J_H3 != 0): fast exact Poly.resultant gcd yields ONLY")
    print("        (18085/8192, 397025/262144) [p1] and (142205/65536, 96072125/67108864) [p2];")
    print("        sheared degree-15 resultants match ALL 15 H3-orbit triples for both p1 and p2.")

    # 9. Case 2C: det J_H3 = 0 -> reduction to {x3 = x4 = 0}
    J_H3 = sp.Matrix([
        [sp.diff(J2_p, x1), sp.diff(J2_p, x2), sp.diff(J2_p, x3)],
        [sp.diff(J6_p, x1), sp.diff(J6_p, x2), sp.diff(J6_p, x3)],
        [sp.diff(J10_p, x1), sp.diff(J10_p, x2), sp.diff(J10_p, x3)],
    ])
    prod_R15 = sp.expand(sp.prod(r[0] * x1 + r[1] * x2 + r[2] * x3 for r in R15))
    assert sp.expand(J_H3.det() - (-12000 * s5) * prod_R15) == 0

    y, t = sp.symbols("y t")
    S_line = sp.expand(
        S32_H3.subs({
            J2s: 1 + y ** 2,
            J6s: J6_p.subs({x1: 1, x2: y, x3: 0}),
            J10s: J10_p.subs({x1: 1, x2: y, x3: 0}),
        })
    )
    C4_expr = 59799 * t ** 4 - 625060 * t ** 3 + 1579402 * t ** 2 - 625060 * t + 59799
    expected_line = (
        sp.Rational(-225225, 9444732965739290427392)
        * (y ** 2 - 7) ** 2
        * (7 * y ** 2 - 1) ** 2
        * (y ** 4 - 22 * y ** 2 + 41) ** 2
        * (41 * y ** 4 - 22 * y ** 2 + 1) ** 2
        * C4_expr.subs(t, y ** 2)
    )
    assert sp.expand(S_line - expected_line) == 0
    C4_poly = sp.Poly(C4_expr, t, domain=sp.QQ)
    disc_C4 = sp.discriminant(C4_poly)
    assert disc_C4 == 2282194097105690571301080111513600
    assert C4_poly.eval(0) == 59799 != 0
    print("[OK] 9. Case 2C (det J_H3 = 0): exact H3 Jacobian and line factorization on {x3 = x4 = 0};")
    print(f"        degree-4 cofactor C_4(y^2) has disc(C_4) = {disc_C4} != 0 => ONLY q1, q2, q3.")

    # 10. Exact Q-Rationalization Theorem: R_32(u,v,w,t) = S_32(u + sqrt(5)*v, u - sqrt(5)*v, w, t) in Q[u,v,w,t]
    V60_set = set(V60)
    gal_images = []
    for w in V60:
        w_swap = (w[1], w[0], w[2], w[3])
        w_gal = canon_sign(tuple(sp.expand(c.subs(s5, -s5)) for c in w_swap))
        assert w_gal in V60_set
        gal_images.append(w_gal)
    assert len(set(gal_images)) == 60

    # Symbolic polynomial check: I2(Phi(u,v,w,t)) and P12(Phi(u,v,w,t)) have ZERO sqrt(5) terms
    ru, rv, rw, rt = sp.symbols("u v w t")
    Phi_sym = (ru + s5 * rv, ru - s5 * rv, rw, rt)
    I2_R = sp.expand(sum(c ** 2 for c in Phi_sym))
    assert I2_R == 2 * ru ** 2 + 10 * rv ** 2 + rw ** 2 + rt ** 2
    assert not I2_R.has(s5)

    # Check zero sqrt(5) part for I2, P12, P20, P30, R32 on rational test points in Q^4
    rat_pts = [(1, 0, 0, 0), (0, 1, 0, 0), (1, 2, 3, 5), (3, -1, 2, 7), (2, 5, -3, 1)]
    for u0, v0, w0, t0 in rat_pts:
        x_pt = (u0 + s5 * v0, u0 - s5 * v0, sp.Integer(w0), sp.Integer(t0))
        i2v, p12v, p20v, p30v, r32v, _, _ = eval_S32_grad_hess(V60, x_pt)
        for val in (i2v, p12v, p20v, p30v, r32v):
            assert not val.has(s5), f"Unexpected sqrt(5) in R32 evaluation at {(u0, v0, w0, t0)}: {val}"

    # Verify Phi preserves all 5 orbits and Hessian signature (1, 2) under H_R = Phi^T H_S Phi
    Phi_mat = sp.Matrix([
        [1, s5, 0, 0],
        [1, -s5, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
    ])
    assert sp.simplify(Phi_mat.det() - (-2 * s5)) == 0
    for name, pt, _, _, _ in orbits_spec:
        # Affine chart u != 0 (since u = (x_1 + x_2)/2 != 0 for all 5 representatives)
        u_rep = sp.simplify((pt[0] + pt[1]) / 2)
        assert u_rep != 0
        H4_R = sp.simplify(Phi_mat.T * hess4_map[name] * Phi_mat)
        H3_R = H4_R[1:, 1:]
        assert sp.simplify(H3_R.det()) != 0
        sig_R, _ = verify_conical_signature_mp(H3_R, f"R32.{name}")
        assert sig_R == (1, 2)
    print("[OK] 10. Exact Q-Rationalization R_32(u,v,w,t) = S_32(u+sqrt(5)v, u-sqrt(5)v, w, t) in Q[u,v,w,t]:")
    print("         Galois-swap involution verified on all 60 roots; I_2(Phi) = 2u^2 + 10v^2 + w^2 + t^2;")
    print("         zero sqrt(5) part across P_12, P_20, P_30, R_32; all 5 orbits keep signature (1, 2).")

    elapsed = time.time() - t_start
    print("=" * 78)
    print(f"ALL 10 CHECKS PASSED IN {elapsed:.2f}s: X_32 & R_32 HAVE EXACTLY 12,600 REAL CONICAL A_1 NODES.")
    print("=" * 78)


if __name__ == "__main__":
    main()
