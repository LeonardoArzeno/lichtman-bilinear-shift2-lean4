/-
# O fator dos primos ≤ z: holomorfia e cota   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "use a GRH da openai para provar a Prop81". Este arquivo trata o fator
  E_z(w) = ∏_{p ≤ z} (1 − χ(p) p^{−w})^{−1}, que separa a restrição z-áspera: holomorfia em Re w > 0 e
  a cota |E_z(σ + it)| ≤ (1 + log z)^{26} para σ ≥ 1 − η com η·log z ≤ 1 (comparação com ζ(1 + 1/log z),
  sem Mertens).

DEFINIÇÕES
  Ez χ z w = ∏_{p primo, p ≤ z} (1 − χ(p) p^{−w})^{−1}.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `norm_chi_cpow_le`   : |χ(p) p^{−w}| ≤ p^{−Re w}.
  * `differentiableOn_Ez`: E_z holomorfa em Re w > 0.
  * `norm_Ez_le`         : |E_z(w)| ≤ ∏_{p ≤ z} (1 − p^{−Re w})^{−1}.
  * `soma_rpow_primos_le`: Σ_{p ≤ z} p^{−σ'} ≤ log(1 + 1/(σ' − 1)), σ' > 1.
  * `soma_inv_primos_le` : Σ_{p ≤ z} 1/p ≤ e·log(1 + log z), z ≥ 3.
  * `prod_real_le`       : ∏_{p ≤ z} (1 − p^{−σ})^{−1} ≤ (1 + log z)^{26}, z ≥ 3, σ ≥ 1/2, σ ≥ 1 − η,
                           η·log z ≤ 1.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1GRHInversa
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open Complex

namespace H1Lichtman

/-- O fator dos primos ≤ z. -/
noncomputable def Ez {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℝ) (w : ℂ) : ℂ :=
  ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 - χ (p : ZMod q) * (p : ℂ) ^ (-w))⁻¹

theorem primo_le_z {z : ℝ} (hz : 0 ≤ z) {p : ℕ} (hp : p ∈ Nat.primesBelow (⌊z⌋₊ + 1)) :
    (p : ℝ) ≤ z ∧ p.Prime := by
  rw [Nat.mem_primesBelow] at hp
  refine ⟨?_, hp.2⟩
  have : p ≤ ⌊z⌋₊ := by omega
  exact (Nat.cast_le.mpr this).trans (Nat.floor_le hz)

theorem norm_chi_cpow_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    (w : ℂ) : ‖χ (p : ZMod q) * (p : ℂ) ^ (-w)‖ ≤ (p : ℝ) ^ (-w.re) := by
  rw [norm_mul]
  have h1 := DirichletCharacter.norm_le_one χ (p : ZMod q)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have e : ((p : ℂ)) = (((p : ℝ)) : ℂ) := by push_cast; rfl
  rw [e, norm_cpow_eq_rpow_re_of_pos hp0, neg_re]
  calc ‖χ (p : ZMod q)‖ * (p : ℝ) ^ (-w.re) ≤ 1 * (p : ℝ) ^ (-w.re) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp0.le _)
    _ = (p : ℝ) ^ (-w.re) := one_mul _

theorem rpow_primo_lt_one {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) : (p : ℝ) ^ (-σ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

theorem fator_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    {w : ℂ} (hw : 0 < w.re) : 1 - χ (p : ZMod q) * (p : ℂ) ^ (-w) ≠ 0 := by
  intro h0
  have h1 : χ (p : ZMod q) * (p : ℂ) ^ (-w) = 1 := by linear_combination -h0
  have h2 := norm_chi_cpow_le χ hp w
  rw [h1, norm_one] at h2
  linarith [rpow_primo_lt_one hp hw]

theorem differentiableOn_Ez {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℝ) :
    DifferentiableOn ℂ (Ez χ z) {w : ℂ | 0 < w.re} := by
  have hfac : ∀ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), DifferentiableOn ℂ
      (fun w : ℂ => (1 - χ (p : ZMod q) * (p : ℂ) ^ (-w))⁻¹) {w : ℂ | 0 < w.re} := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    refine DifferentiableOn.inv ?_ (fun w hw => fator_ne_zero χ hpp hw)
    intro w _
    exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul
      ((differentiableAt_id.neg).const_cpow (Or.inl hpc)))).differentiableWithinAt
  exact DifferentiableOn.fun_finsetProd (u := Nat.primesBelow (⌊z⌋₊ + 1))
    (f := fun (p : ℕ) (w : ℂ) => (1 - χ (p : ZMod q) * (p : ℂ) ^ (-w))⁻¹) hfac

theorem norm_Ez_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℝ) {w : ℂ}
    (hw : 0 < w.re) :
    ‖Ez χ z w‖ ≤ ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 - (p : ℝ) ^ (-w.re))⁻¹ := by
  unfold Ez
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p hp => ?_)
  have hpp : p.Prime := (Nat.mem_primesBelow.mp hp).2
  have h1 := norm_chi_cpow_le χ hpp w
  have h2 := rpow_primo_lt_one hpp hw
  rw [norm_inv]
  have h3 : 1 - (p : ℝ) ^ (-w.re) ≤ ‖1 - χ (p : ZMod q) * (p : ℂ) ^ (-w)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (χ (p : ZMod q) * (p : ℂ) ^ (-w))
    rw [norm_one] at this
    linarith
  exact inv_anti₀ (by linarith) h3

/-! ## A cota real -/

/-- `n ↦ n^{-σ}` como homomorfismo multiplicativo. -/
noncomputable def potHom (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' m n := by
    push_cast
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem summable_potHom {σ : ℝ} (hσ : 1 < σ) : Summable (potHom σ) := by
  have := (Real.summable_nat_rpow (p := -σ)).mpr (by linarith)
  exact this.congr fun n => rfl

theorem tsum_potHom_le {σ : ℝ} (hσ : 1 < σ) : ∑' n : ℕ, potHom σ n ≤ 1 + 1 / (σ - 1) := by
  have hs := summable_potHom hσ
  rw [hs.tsum_eq_zero_add]
  have h0 : potHom σ 0 = 0 := by
    show ((0 : ℕ) : ℝ) ^ (-σ) = 0
    rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
  rw [h0, zero_add]
  have := tsum_rpow_le hσ
  convert this using 2
  funext n
  show ((n + 1 : ℕ) : ℝ) ^ (-σ) = ((n : ℝ) + 1) ^ (-σ)
  push_cast; rfl

theorem prod_primos_le {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    ∏ p ∈ Nat.primesBelow N, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 1 + 1 / (σ - 1) := by
  have h := EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers (summable_potHom hσ) N
  have e : ∏ p ∈ Nat.primesBelow N, (1 - (p : ℝ) ^ (-σ))⁻¹ =
      ∏ p ∈ Nat.primesBelow N, (1 - potHom σ p)⁻¹ := rfl
  rw [e, h]
  refine le_trans ?_ (tsum_potHom_le hσ)
  exact (summable_potHom hσ).tsum_subtype_le (potHom σ) (Nat.smoothNumbers N)
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) (-σ))

theorem log_inv_um_menos_ge {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : u ≤ Real.log (1 - u)⁻¹ := by
  rw [Real.log_inv]
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - u by linarith)
  linarith

theorem log_inv_um_menos_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 0.7072) :
    Real.log (1 - u)⁻¹ ≤ 3.5 * u := by
  have hpos : 0 < 1 - u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  have e : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
  rw [e] at h
  refine h.trans ?_
  rw [div_le_iff₀ hpos]
  nlinarith

theorem soma_rpow_primos_le {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    ∑ p ∈ Nat.primesBelow N, (p : ℝ) ^ (-σ) ≤ Real.log (1 + 1 / (σ - 1)) := by
  have hlt : ∀ p ∈ Nat.primesBelow N, (p : ℝ) ^ (-σ) < 1 :=
    fun p hp => rpow_primo_lt_one (Nat.mem_primesBelow.mp hp).2 (by linarith)
  have hpos : ∀ p ∈ Nat.primesBelow N, 0 < (1 - (p : ℝ) ^ (-σ))⁻¹ :=
    fun p hp => inv_pos.mpr (by linarith [hlt p hp])
  calc ∑ p ∈ Nat.primesBelow N, (p : ℝ) ^ (-σ)
      ≤ ∑ p ∈ Nat.primesBelow N, Real.log (1 - (p : ℝ) ^ (-σ))⁻¹ :=
        Finset.sum_le_sum fun p hp =>
          log_inv_um_menos_ge (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hlt p hp)
    _ = Real.log (∏ p ∈ Nat.primesBelow N, (1 - (p : ℝ) ^ (-σ))⁻¹) :=
        (Real.log_prod (fun p hp => (hpos p hp).ne')).symm
    _ ≤ Real.log (1 + 1 / (σ - 1)) :=
        Real.log_le_log (Finset.prod_pos hpos) (prod_primos_le hσ N)

theorem soma_inv_primos_le {z : ℝ} (hz : 3 ≤ z) :
    ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 : ℝ) / p ≤ Real.exp 1 * Real.log (1 + Real.log z) := by
  have hL : 1 < Real.log z := by
    have hz' : Real.exp 1 < z := by
      have := Real.exp_one_lt_d9; linarith
    rw [Real.lt_log_iff_exp_lt (by linarith)]; exact hz'
  set σ' : ℝ := 1 + 1 / Real.log z with hσ'
  have hσ'1 : 1 < σ' := by
    have h0 : 0 < 1 / Real.log z := one_div_pos.mpr (by linarith)
    rw [hσ']; linarith
  have hσ'e : 1 / (σ' - 1) = Real.log z := by
    rw [hσ', add_sub_cancel_left, one_div_one_div]
  have h1 := soma_rpow_primos_le hσ'1 (⌊z⌋₊ + 1)
  rw [hσ'e] at h1
  have hcmp : ∀ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 : ℝ) / p ≤ Real.exp 1 * (p : ℝ) ^ (-σ') := by
    intro p hp
    obtain ⟨hpz, hpp⟩ := primo_le_z (by linarith) hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpe : (p : ℝ) ^ (1 / Real.log z) ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos hp0]
      apply Real.exp_le_exp.mpr
      rw [mul_one_div, div_le_one (by linarith)]
      exact Real.log_le_log hp0 hpz
    have hq0 : 0 < (p : ℝ) ^ (1 / Real.log z) := Real.rpow_pos_of_pos hp0 _
    have e : (p : ℝ) ^ (-σ') = (1 / p) / (p : ℝ) ^ (1 / Real.log z) := by
      rw [hσ', neg_add, Real.rpow_add hp0, Real.rpow_neg hp0.le, Real.rpow_neg hp0.le,
        Real.rpow_one]
      ring
    rw [e, mul_div_assoc', le_div_iff₀ hq0]
    have hpinv : 0 ≤ 1 / (p : ℝ) := by positivity
    nlinarith
  calc ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 : ℝ) / p
      ≤ ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), Real.exp 1 * (p : ℝ) ^ (-σ') := Finset.sum_le_sum hcmp
    _ = Real.exp 1 * ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (p : ℝ) ^ (-σ') := by rw [Finset.mul_sum]
    _ ≤ Real.exp 1 * Real.log (1 + Real.log z) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le

theorem rpow_meio_le : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 0.7072 := by
  have hs : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  rw [Real.rpow_neg (by norm_num), hs]
  have h1 : (1.4141 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith [show (1 : ℝ) / 0.7072 ≤ 1.4141 by norm_num, show (0.7072 : ℝ)⁻¹ = 1 / 0.7072 by norm_num]

/-- **A cota real do produto dos primos ≤ z.** -/
theorem prod_real_le {z η σ : ℝ} (hz : 3 ≤ z) (hη : 0 < η) (hηz : η * Real.log z ≤ 1)
    (hσ1 : 1 - η ≤ σ) (hσ2 : 1 / 2 ≤ σ) :
    ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ (1 + Real.log z) ^ 26 := by
  set S := Nat.primesBelow (⌊z⌋₊ + 1) with hS
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hu1 : ∀ p ∈ S, (p : ℝ) ^ (-σ) ≤ Real.exp 1 * (1 / p) := by
    intro p hp
    obtain ⟨hpz, hpp⟩ := primo_le_z (by linarith) hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have a1 : (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (η - 1) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have a2 : (p : ℝ) ^ (η - 1) = (p : ℝ) ^ η * (1 / p) := by
      rw [Real.rpow_sub hp0, Real.rpow_one, div_eq_mul_one_div]
    have a3 : (p : ℝ) ^ η ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos hp0]
      apply Real.exp_le_exp.mpr
      have := Real.log_le_log hp0 hpz
      nlinarith
    rw [a2] at a1
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    nlinarith
  have hu2 : ∀ p ∈ S, (p : ℝ) ^ (-σ) ≤ 0.7072 := by
    intro p hp
    have hpp := (Nat.mem_primesBelow.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp1 : (1 : ℝ) ≤ p := by linarith
    calc (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
      _ ≤ 0.7072 := rpow_meio_le
  have hpos : ∀ p ∈ S, 0 < (1 - (p : ℝ) ^ (-σ))⁻¹ :=
    fun p hp => inv_pos.mpr (by linarith [hu2 p hp])
  have hsum := soma_inv_primos_le hz
  have he : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have hlog1 : 0 ≤ Real.log (1 + Real.log z) := Real.log_nonneg (by linarith)
  have hlog : Real.log (∏ p ∈ S, (1 - (p : ℝ) ^ (-σ))⁻¹) ≤ 26 * Real.log (1 + Real.log z) := by
    rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
    calc ∑ p ∈ S, Real.log (1 - (p : ℝ) ^ (-σ))⁻¹
        ≤ ∑ p ∈ S, 3.5 * (Real.exp 1 * (1 / (p : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          refine (log_inv_um_menos_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hu2 p hp)).trans ?_
          linarith [hu1 p hp]
      _ = 3.5 * Real.exp 1 * ∑ p ∈ S, (1 : ℝ) / p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ 3.5 * Real.exp 1 * (Real.exp 1 * Real.log (1 + Real.log z)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (3.5 * Real.exp 1 * Real.exp 1) * Real.log (1 + Real.log z) := by ring
      _ ≤ 26 * Real.log (1 + Real.log z) := by
          apply mul_le_mul_of_nonneg_right _ hlog1
          have he0 := Real.exp_pos 1
          nlinarith
  have hprod_pos : 0 < ∏ p ∈ S, (1 - (p : ℝ) ^ (-σ))⁻¹ := Finset.prod_pos hpos
  calc ∏ p ∈ S, (1 - (p : ℝ) ^ (-σ))⁻¹ = Real.exp (Real.log (∏ p ∈ S, (1 - (p : ℝ) ^ (-σ))⁻¹)) :=
        (Real.exp_log hprod_pos).symm
    _ ≤ Real.exp (26 * Real.log (1 + Real.log z)) := Real.exp_le_exp.mpr hlog
    _ = (1 + Real.log z) ^ 26 := by
        rw [show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
          Real.exp_log (by linarith)]

end H1Lichtman

#print axioms H1Lichtman.differentiableOn_Ez
#print axioms H1Lichtman.norm_Ez_le
#print axioms H1Lichtman.prod_real_le
