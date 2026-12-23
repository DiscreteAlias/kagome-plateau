import Kagome.Closing

/-!
Original manuscript §6.4, separate from the short bulk guide.
G denotes L/g. The disk and annulus coefficients here have different
scales from the guide. The inputs include the lower bound on G.
-/

set_option autoImplicit false

namespace Kagome.Paper

inductive Geometry
  | disk
  | annulus

def exponent : Geometry → ℕ
  | .disk => 8 + 2 * 128
  | .annulus => 16 + 32 * 128

noncomputable def alpha (r : Geometry) : ℝ := 1 / 2^(exponent r)
noncomputable def epsilon : ℝ := 2^9 / 2^(128 * 256)

theorem eps_small : epsilon ≤ 1/2 := by
  unfold epsilon
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

theorem eps_absorbed (r : Geometry) : 2^23 * epsilon ≤ alpha r / 32 := by
  unfold epsilon alpha
  rw [mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, show (32 : ℝ) = 2^5 by norm_num, ← pow_add, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by cases r <;> decide)

/-- The linear combination giving (22) holds for any such coefficients.
D is 6(q − ⟨k⟩). This step does not require a sharp sector. -/
theorem combine {α ε G E f z ι D : ℝ}
    (hG : 2^47 ≤ G) (hε : ε ≤ 1/2) (ha : 2^23 * ε ≤ α / 32)
    (hf : 0 ≤ f) (hz : 0 ≤ z) (hE : 0 ≤ E)
    (patch : ι ≤ G * E)
    (ambiguity : z ≤ ε * (f + z) + 2^36 * E)
    (counting : α / 16 * f - 2^22 * z - 2^12 * ι ≤ D) :
    α / 32 * f ≤ D + 2^13 * G * E := by
  have hz' : z ≤ 2 * ε * f + 2^37 * E := by
    linarith only [ambiguity, mul_le_mul_of_nonneg_right hε hz]
  have habs := mul_le_mul_of_nonneg_right ha hf
  have hscale := mul_le_mul_of_nonneg_right hG hE
  linarith only [counting, patch, hz', habs, hscale]

structure Estimates (r : Geometry) (G D E : ℝ) where
  f : ℝ
  z : ℝ
  ι : ℝ
  hf : 0 ≤ f
  hz : 0 ≤ z
  hι : 0 ≤ ι
  hE : 0 ≤ E
  patch : ι ≤ G * E
  ambiguity : z ≤ epsilon * (f + z) + 2^36 * E
  counting : alpha r / 16 * f - 2^22 * z - 2^12 * ι ≤ D

variable {r : Geometry} {G D E : ℝ}

theorem eq22 (hG : 2^47 ≤ G) (a : Estimates r G D E) :
    alpha r / 32 * a.f ≤ D + 2^13 * G * E :=
  combine hG eps_small (eps_absorbed r) a.hf a.hz a.hE a.patch a.ambiguity a.counting

theorem eq23 (q : ℕ) (hG : 2^47 ≤ G)
    (a : Estimates r G (6 * ((q : ℝ) - ((q + 1 : ℕ) : ℝ))) E) :
    6 + alpha r / 32 * a.f ≤ 2^13 * G * E := by
  have h := eq22 hG a
  have hcast : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by simp
  linarith only [h, hcast]

/-- With G = L/g the coefficient here is exactly g/(2^12 L). -/
theorem sector (q k : ℕ) (hG : 2^47 ≤ G)
    (a : Estimates r G (6 * ((q : ℝ) - k)) E) :
    1 / (2^12 * G) * ((k : ℝ) - q) ≤ E := by
  have hpos : 0 < G := lt_of_lt_of_le (by norm_num) hG
  have ha : 0 ≤ alpha r / 32 := by unfold alpha; positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2^12 * G)]
  linarith only [eq22 hG a, mul_nonneg ha a.hf, mul_nonneg hpos.le a.hE]

theorem rate_eq (L g : ℝ) : 1 / (2^12 * (L/g)) = g / (2^12 * L) := by
  rw [mul_div_assoc', div_div_eq_mul_div, one_mul]

end Kagome.Paper
