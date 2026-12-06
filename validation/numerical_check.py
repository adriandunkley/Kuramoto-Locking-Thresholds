"""Numerical tests of the locking thresholds, built from the Kuramoto equations.

Nothing here uses Lean. The "brute force" threshold never uses the criterion that the Lean
theorem `locks_iff` proves: it searches directly for zeros of the vector field.
Run: python validation/numerical_check.py   (about 1 minute)
"""
import json, os, sys
import numpy as np
from scipy.optimize import minimize_scalar
from scipy.integrate import solve_ivp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

rng = np.random.default_rng(1975)
HERE = os.path.dirname(os.path.abspath(__file__))
FIG = os.path.join(HERE, "..", "paper", "figures")
os.makedirs(FIG, exist_ok=True)
results, fails = {}, []

def report(name, ok, **kw):
    kw = {k: (float(v) if isinstance(v, np.floating) else v) for k, v in kw.items()}
    results[name] = dict(passed=bool(ok), **kw)
    print(("PASS " if ok else "FAIL ") + name, kw)
    if not ok: fails.append(name)

KAPPA3 = np.sqrt((69 - 11 * np.sqrt(33)) / 2)

# ----------------------------------------------------------------------------------------------
# The model and two independent ways to get the threshold
# ----------------------------------------------------------------------------------------------
def field(theta, omega, K):
    """theta_i' = omega_i + (K/N) sum_j sin(theta_j - theta_i)."""
    S, C = np.sin(theta).sum(), np.cos(theta).sum()
    return omega + (K / len(omega)) * (S * np.cos(theta) - C * np.sin(theta))

def jacobian(theta, K):
    """d field_i / d theta_j, from the equations of motion."""
    c = np.cos(theta[None, :] - theta[:, None]) * (K / len(theta))
    np.fill_diagonal(c, 0.0)
    return c - np.diag(c.sum(axis=1))

def solve_from(K, dev, x0, iters=80):
    """Damped Newton iteration for a zero of the field, with oscillator 0 pinned at phase 0."""
    F = lambda th: field(np.concatenate([[0.0], th]), dev, K)[1:]
    x = np.array(x0, float); r = F(x)
    for _ in range(iters):
        nr = np.abs(r).max()
        if nr < 1e-12: return x
        J = jacobian(np.concatenate([[0.0], x]), K)[1:, 1:]
        try:
            step = np.linalg.solve(J, -r)
        except np.linalg.LinAlgError:
            step = np.linalg.lstsq(J, -r, rcond=None)[0]
        t = 1.0
        while t > 1e-6:
            xn = x + t * step; rn = F(xn)
            if np.abs(rn).max() < nr: break
            t /= 2
        else:
            return None
        x, r = xn, rn
    return x if np.abs(r).max() < 1e-10 else None

def has_locked(K, omega, tries=40, guess=None):
    """Is there a phase-locked state? Search for a zero of the field in the co-rotating frame:
    first by following a known locked state down from a larger coupling, then from random starts."""
    N = len(omega); dev = omega - omega.mean()
    if guess is not None:
        K0, x = guess
        for Kstep in np.linspace(K0, K, 41)[1:]:
            x = solve_from(Kstep, dev, x)
            if x is None: break
        if x is not None: return True, x
    for _ in range(tries):
        x = solve_from(K, dev, rng.uniform(-np.pi, np.pi, N - 1))
        if x is not None: return True, x
    return False, None

def kc_brute(omega, steps=34):
    spread = omega.max() - omega.min()
    lo, hi = 0.0, 1.5 * spread + 1e-9
    ok, x = has_locked(hi, omega, guess=(hi, np.zeros(len(omega) - 1)))
    assert ok
    guess = (hi, x)
    for _ in range(steps):
        mid = (lo + hi) / 2
        ok, x = has_locked(mid, omega, guess=guess)
        if ok: hi, guess = mid, (mid, x)
        else: lo = mid
    return hi

def kc_criterion(omega):
    """inf over u of N u^2 / sum sqrt(u^2 - d_i^2): the criterion proved in Lean (`locks_iff`)."""
    N = len(omega); dev = omega - omega.mean(); m = np.abs(dev).max()
    f = lambda u: N * u * u / np.sqrt(np.maximum(u * u - dev**2, 0)).sum()
    us = m * (1 + np.logspace(-9, 0.5, 4000))
    vals = np.array([f(u) for u in us]); i = int(vals.argmin())
    r = minimize_scalar(f, bounds=(us[max(i - 1, 0)], us[min(i + 1, len(us) - 1)]), method="bounded",
                        options={"xatol": 1e-15})
    return min(r.fun, vals.min())

TOL = 2e-4

# 1. two oscillators (Adler)
err = 0.0
for _ in range(4):
    om = rng.normal(size=2)
    err = max(err, abs(kc_brute(om) - abs(om[0] - om[1])) / abs(om[0] - om[1]))
report("N = 2: brute-force threshold equals |w0 - w1|", err < TOL, rel_error=err)

# 2. two clusters
rows, err = [], 0.0
for N in (3, 4, 5, 6, 8, 16):
    for p in range(1, N):
        if N == 8 and p not in (1, 4, 7): continue
        if N == 16 and p not in (1, 8, 12, 15): continue
        D = float(rng.uniform(0.5, 2.0)); om = np.where(np.arange(N) < p, 0.3 + D, 0.3)
        kb = kc_brute(om); kcr = kc_criterion(om)
        rows.append((N, p, round(float(kb / D), 6), round(float(kcr / D), 9)))
        err = max(err, abs(kb - D) / D, abs(kcr - D) / D)
report("two clusters: threshold equals the spread D for every split", err < TOL, rel_error=err, rows=rows)

# 3. three equally spaced
k3b = kc_brute(np.array([1.0, 0.0, -1.0])); k3c = kc_criterion(np.array([1.0, 0.0, -1.0]))
report("three equally spaced: threshold equals sqrt((69 - 11 sqrt 33)/2) Delta",
       abs(k3b - KAPPA3) < TOL and abs(k3c - KAPPA3) < 1e-9, brute=k3b, criterion=k3c, closed_form=KAPPA3)

# 3b. four equally spaced
KAPPA4 = np.sqrt((595 + 73 * np.sqrt(73)) / 216)
om4 = np.array([1.5, 0.5, -0.5, -1.5])
k4b, k4c = kc_brute(om4), kc_criterion(om4)
report("four equally spaced: threshold equals sqrt((595 + 73 sqrt 73)/216) Delta",
       abs(k4b - KAPPA4) < TOL and abs(k4c - KAPPA4) < 1e-9, brute=k4b, criterion=k4c, closed_form=KAPPA4)

# 3c. the easiest configuration with a given spread: two outliers, the rest midway
def centred(N, D):
    om = np.zeros(N); om[0], om[-1] = D / 2, -D / 2
    return om
cN = {N: kc_criterion(centred(N, 1.0)) for N in (3, 4, 5, 6, 8, 12)}
ok, worst = True, 1e9
for N in cN:
    for _ in range(400):
        om = rng.uniform(-0.5, 0.5, N); om[0], om[-1] = 0.5, -0.5      # spread exactly 1
        r = kc_criterion(om) - cN[N]
        worst = min(worst, r); ok &= r > -1e-10
report("2400 random sets with spread 1: none locks below the centred configuration", ok,
       smallest_margin=worst, centred_thresholds={str(N): round(float(v), 8) for N, v in cN.items()})
report("centred thresholds: kappa3/2 for N = 3 and 4/(3 sqrt 3) for N = 4",
       abs(cN[3] - KAPPA3 / 2) < 1e-10 and abs(cN[4] - 4 / (3 * np.sqrt(3))) < 1e-10
       and abs(kc_brute(centred(4, 1.0)) - 4 / (3 * np.sqrt(3))) < TOL)

# 4. random frequencies: brute force against the criterion, and the two-sided bounds
err, sandwich, rows = 0.0, True, []
for N in (3, 4, 5, 6):
    for _ in range(3):
        om = rng.normal(size=N); D = om.max() - om.min(); m = np.abs(om - om.mean()).max()
        kb, kcr = kc_brute(om), kc_criterion(om)
        err = max(err, abs(kb - kcr) / kcr)
        sandwich &= (N * D / (2 * (N - 1)) <= kcr + 1e-12) and (kcr <= D + 1e-12) and (m <= kcr + 1e-12) and (kcr <= 2 * m + 1e-12)
        rows.append((N, round(float(kcr / D), 6), round(N / (2 * (N - 1)), 6)))
report("random frequencies, N = 3..6: brute force equals the criterion", err < TOL, rel_error=err)
report("random frequencies: N D/(2(N-1)) <= Kc <= D and max|d| <= Kc <= 2 max|d|", sandwich, rows=rows)
big = True
for _ in range(2000):
    N = int(rng.integers(2, 40)); om = rng.standard_cauchy(size=N) if rng.random() < 0.3 else rng.normal(size=N)
    D = om.max() - om.min(); kcr = kc_criterion(om)
    big &= (N * D / (2 * (N - 1)) <= kcr * (1 + 1e-9)) and (kcr <= D * (1 + 1e-9))
report("2000 random frequency sets, N up to 39: N D/(2(N-1)) <= Kc <= D (criterion)", big)

# 5. dynamics on either side of the threshold, three equally spaced
def mean_freqs(K, omega, T=1500.0, seed=0):
    r = np.random.default_rng(seed)
    sol = solve_ivp(lambda t, th: field(th, omega, K), (0, T), r.uniform(-0.5, 0.5, len(omega)),
                    method="DOP853", rtol=1e-10, atol=1e-12, t_eval=[T / 2, T])
    return (sol.y[:, 1] - sol.y[:, 0]) / (T / 2)
om3 = np.array([1.0, 0.0, -1.0])
above = np.ptp(mean_freqs(1.02 * KAPPA3, om3)); below = np.ptp(mean_freqs(0.98 * KAPPA3, om3))
report("dynamics: K = 1.02 kappa3 locks, K = 0.98 kappa3 does not", above < 1e-6 and below > 0.1,
       freq_spread_above=float(above), freq_spread_below=float(below))

# 6. the polytope bound of Garijo, Gomez and Arenas, in the K/N normalization:
#    K_b = sum_j |w_j - w_ref| for a chosen reference oscillator.
def polytope_bound(omega):
    return min(np.abs(omega - w).sum() for w in omega)
rows = []
for N in (4, 8, 16):
    for p in sorted({1, N // 4, N // 2}):
        om = np.where(np.arange(N) < p, 1.0, 0.0)
        rows.append((N, p, polytope_bound(om), kc_criterion(om)))
ok = all(abs(b - min(p, N - p)) < 1e-12 and abs(k - 1) < 1e-9 for N, p, b, k in rows)
report("two clusters: polytope bound is min(p, N-p) D while the threshold is D", ok, rows=[(N, p, float(b), round(float(k), 9)) for N, p, b, k in rows])
report("three equally spaced: polytope bound is 2 Delta, threshold is 1.7044 Delta",
       abs(polytope_bound(om3) - 2) < 1e-12, bound=float(polytope_bound(om3)), ratio=float(2 / KAPPA3))

# ----------------------------------------------------------------------------------------------
# Figures (legend below each chart)
# ----------------------------------------------------------------------------------------------
BLUE, ORANGE, GREY, GREEN = "#2a6fbb", "#d9822b", "#7a7a7a", "#3c8d5a"
plt.rcParams.update({"font.size": 10, "axes.spines.top": False, "axes.spines.right": False})

# Figure 1: three oscillators (1, s, -1)
fig, ax = plt.subplots(figsize=(6.2, 4.6))
ss = np.linspace(-1, 1, 201)
ax.plot(ss, [kc_criterion(np.array([1.0, s, -1.0])) for s in ss], "-", color=BLUE, lw=1.6,
        label=r"threshold $K_c$ from the criterion (Theorem 1)")
sb = np.linspace(-1, 1, 9)
ax.plot(sb, [kc_brute(np.array([1.0, s, -1.0])) for s in sb], "o", color=ORANGE, ms=5,
        label="direct search for locked states")
ax.axhline(2.0, color=GREY, lw=1.0, ls="--", label=r"upper bound: the spread $D = 2\Delta$")
ax.axhline(1.5, color=GREY, lw=1.0, ls=":", label=r"lower bound $ND/2(N-1) = 1.5\Delta$")
ax.plot([0], [KAPPA3], "s", color=GREEN, ms=7, label=r"$\kappa_3 = \sqrt{(69-11\sqrt{33})/2} = 1.7044$")
ax.set_xlabel(r"position $s$ of the middle frequency, $\omega = (\Delta,\, s\Delta,\, -\Delta)$")
ax.set_ylabel(r"$K_c/\Delta$"); ax.set_ylim(1.4, 2.1)
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.24), frameon=False, ncol=1)
fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_three.pdf")); fig.savefig(os.path.join(FIG, "fig_three.png"), dpi=200); plt.close(fig)

# Figure 2: long-time mean frequencies against K, three equally spaced
fig, ax = plt.subplots(figsize=(6.2, 3.9))
Ks = np.concatenate([np.linspace(0.05, 1.6, 32), np.linspace(1.62, 1.78, 17), np.linspace(1.8, 2.4, 7)])
F = np.array([mean_freqs(K, om3, T=1200.0) for K in Ks])
for j, (col, lab) in enumerate([(BLUE, r"oscillator 1, $\omega = +\Delta$"), (GREY, r"oscillator 2, $\omega = 0$"),
                                (ORANGE, r"oscillator 3, $\omega = -\Delta$")]):
    ax.plot(Ks, F[:, j], "-", color=col, lw=1.5, label=lab)
ax.axvline(KAPPA3, color=GREEN, lw=1.0, ls="--", label=r"$K = \kappa_3\Delta$")
ax.set_xlabel(r"coupling $K/\Delta$"); ax.set_ylabel(r"long-time mean frequency $/\Delta$")
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2), frameon=False, ncol=2)
fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_tree.pdf")); fig.savefig(os.path.join(FIG, "fig_tree.png"), dpi=200); plt.close(fig)

# Figure 3: two clusters, N = 16
fig, ax = plt.subplots(figsize=(6.2, 3.9))
N = 16; ps = np.arange(1, N)
ax.plot(ps, [kc_criterion(np.where(np.arange(N) < p, 1.0, 0.0)) for p in ps], "-", color=BLUE, lw=1.6,
        label=r"threshold $K_c = D$ (Theorem 3)")
pb = [1, 2, 4, 8, 12, 14, 15]
ax.plot(pb, [kc_brute(np.where(np.arange(N) < p, 1.0, 0.0), steps=26) for p in pb], "o", color=ORANGE, ms=5,
        label="direct search for locked states")
ax.plot(ps, [polytope_bound(np.where(np.arange(N) < p, 1.0, 0.0)) for p in ps], "s--", color=GREY, ms=4, lw=1.0,
        label=r"polytope bound $\min(p, N-p)\,D$")
ax.axhline(N / (2 * (N - 1)), color=GREEN, lw=1.0, ls=":", label=r"lower bound $ND/2(N-1)$")
ax.set_xlabel(r"size $p$ of the fast cluster, $N = 16$"); ax.set_ylabel(r"coupling $/D$"); ax.set_xticks(ps)
ax.set_ylim(0, 8.6)
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2), frameon=False, ncol=2)
fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_clusters.pdf")); fig.savefig(os.path.join(FIG, "fig_clusters.png"), dpi=200); plt.close(fig)

json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
print("\nALL CHECKS PASSED" if not fails else f"\nFAILED: {fails}")
sys.exit(0 if not fails else 1)
