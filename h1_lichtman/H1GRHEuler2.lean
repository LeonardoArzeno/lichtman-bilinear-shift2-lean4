/-
# A identidade de Dirichlet do Möbius áspero   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "use a GRH da openai para provar a Prop81". Este arquivo prova, pelos produtos de
  Euler do Mathlib, a identidade
      Σ_n μ(n)R_z(n)χ(n) n^{−w} = E_z(w) · Σ_n χ(n)μ(n) n^{−w}      (Re w > 1),
  que escreve a série de Dirichlet do Möbius áspero como o fator dos primos ≤ z vezes 1/L(w, χ).

DEFINIÇÕES
  Nenhuma nova: `Ez` vem de H1GRHEuler, `nuZ` (= μ·R_z) de VazamentoBase, `Zf` de H1GRHInversa.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `summable_norm_term` : |f| ≤ 1 e Re s > 1 ⟹ Σ_n |f(n) n^{−s}| converge.
  * `hasProd_term`       : f(1) = 1, f multiplicativa em coprimos, |f| ≤ 1, Re s > 1 ⟹
                           L(f, s) = ∏_p Σ_e f(p^e) p^{−es}.
  * `tsum_term_primo`    : f(p^e) = 0 para e ≥ 2 ⟹ Σ_e f(p^e) p^{−es} = 1 + f(p) p^{−s}.
  * `LSeries_nuZ_chi`    : Re w > 1 ⟹ L(μR_zχ, w) = E_z(w) · L(χμ, w).
  * `LSeries_nuZ_chi_Zf` : Re w > 1 ⟹ L(μR_zχ, w) = E_z(w) · Zf χ w.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1GRHEuler
import VazamentoBase
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic

open Complex

namespace H1Lichtman

open CotaDoVazamento

local notation "μ" => ArithmeticFunction.moebius

theorem summable_norm_term {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => ‖LSeries.term f s n‖) := by
  have hsum := summable_rpow hs
  have hb : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ (fun m : ℕ => if m = 0 then (0 : ℝ) else
      ((m : ℝ)) ^ (-s.re)) n := by
    intro n
    rcases n with _ | n
    · simp
    · simp only [Nat.succ_ne_zero, if_false, LSeries.norm_term_eq, if_false]
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hn _), Real.rpow_neg hn.le,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hn _).ne']
      exact hf _
  have hsum' : Summable (fun m : ℕ => if m = 0 then (0 : ℝ) else ((m : ℝ)) ^ (-s.re)) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine hsum.congr fun n => ?_
    simp
  exact hsum'.of_nonneg_of_le (fun _ => norm_nonneg _) hb

theorem term_mul {f : ℕ → ℂ} (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (s : ℂ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    LSeries.term f s (m * n) = LSeries.term f s m * LSeries.term f s n := by
  by_cases hm : m = 0
  · subst hm; simp [LSeries.term_zero]
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
    LSeries.term_of_ne_zero hn, hmul hmn, Nat.cast_mul, natCast_mul_natCast_cpow]
  rw [div_mul_div_comm]

theorem hasProd_term {f : ℕ → ℂ} (hf1 : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ, LSeries.term f s ((p : ℕ) ^ e)) (LSeries f s) := by
  have h1 : LSeries.term f s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero, hf1, Nat.cast_one, one_cpow, div_one]
  exact EulerProduct.eulerProduct_hasProd h1 (fun hmn => term_mul hmul s hmn)
    (summable_norm_term hf hs) (LSeries.term_zero _ _)

theorem tsum_term_primo {f : ℕ → ℂ} (hf1 : f 1 = 1) {p : ℕ} (hp : p.Prime)
    (hsq : ∀ e : ℕ, 2 ≤ e → f (p ^ e) = 0) (s : ℂ) :
    ∑' e : ℕ, LSeries.term f s (p ^ e) = 1 + f p / (p : ℂ) ^ s := by
  have hz : ∀ e ∉ Finset.range 2, LSeries.term f s (p ^ e) = 0 := by
    intro e he
    have h2 : 2 ≤ e := by simp at he; omega
    rw [LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero), hsq e h2, zero_div]
  rw [tsum_eq_sum hz, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    LSeries.term_of_ne_zero one_ne_zero, LSeries.term_of_ne_zero hp.ne_zero, hf1, Nat.cast_one,
    one_cpow, div_one]

/-- `μ·R_z` é multiplicativa em coprimos. -/
theorem nuZ_mul {z : ℝ} {m n : ℕ} (hmn : Nat.Coprime m n) :
    nuZ z (m * n) = nuZ z m * nuZ z n := by
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  rw [nuZ_apply, nuZ_apply, nuZ_apply, Rz_mul hm hn,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn]
  push_cast; ring

theorem nuZ_primo {z : ℝ} {p : ℕ} (hp : p.Prime) :
    nuZ z p = if (p : ℝ) ≤ z then 0 else -1 := by
  rw [nuZ_apply, Rz_apply, ArithmeticFunction.moebius_apply_prime hp]
  have hasp : aspero z p ↔ z < (p : ℝ) := by
    unfold aspero
    rw [Nat.Prime.primeFactors hp]
    simp [hp.ne_zero]
  by_cases hpz : (p : ℝ) ≤ z
  · have : ¬ aspero z p := by rw [hasp]; linarith
    rw [if_neg this, if_pos hpz]; simp
  · have : aspero z p := by rw [hasp]; linarith
    rw [if_pos this, if_neg hpz]; simp

theorem nuZ_primo_pow {z : ℝ} {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) : nuZ z (p ^ e) = 0 := by
  rw [nuZ_apply, ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
  simp

/-- **A identidade de Dirichlet do Möbius áspero.** -/
theorem LSeries_nuZ_chi {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℝ) {w : ℂ}
    (hw : 1 < w.re) :
    LSeries (fun n => ((nuZ z n : ℝ) : ℂ) * χ n) w =
      Ez χ z w * LSeries (fun n => χ n * (μ n : ℂ)) w := by
  have hw0 : 0 < w.re := by linarith
  -- as duas funções
  have h1a : (fun n : ℕ => χ n * (μ n : ℂ)) 1 = 1 := by simp
  have h1b : (fun n : ℕ => ((nuZ z n : ℝ) : ℂ) * χ n) 1 = 1 := by
    simp [nuZ_apply, Rz_apply, aspero_one]
  have hma : ∀ {m n : ℕ}, Nat.Coprime m n →
      (fun n : ℕ => χ n * (μ n : ℂ)) (m * n) =
        (fun n : ℕ => χ n * (μ n : ℂ)) m * (fun n : ℕ => χ n * (μ n : ℂ)) n := by
    intro m n hmn
    simp only [Nat.cast_mul, map_mul,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, Int.cast_mul]
    ring
  have hmb : ∀ {m n : ℕ}, Nat.Coprime m n →
      (fun n : ℕ => ((nuZ z n : ℝ) : ℂ) * χ n) (m * n) =
        (fun n : ℕ => ((nuZ z n : ℝ) : ℂ) * χ n) m * (fun n : ℕ => ((nuZ z n : ℝ) : ℂ) * χ n) n := by
    intro m n hmn
    simp only [Nat.cast_mul, map_mul, nuZ_mul hmn, ofReal_mul]
    ring
  have hba : ∀ n : ℕ, ‖(fun n : ℕ => χ n * (μ n : ℂ)) n‖ ≤ 1 := by
    intro n
    simp only [norm_mul]
    have h1 := DirichletCharacter.norm_le_one χ (n : ZMod q)
    have h2 : ‖(μ n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    calc ‖χ (n : ZMod q)‖ * ‖(μ n : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hbb : ∀ n : ℕ, ‖(fun n : ℕ => ((nuZ z n : ℝ) : ℂ) * χ n) n‖ ≤ 1 := by
    intro n
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := DirichletCharacter.norm_le_one χ (n : ZMod q)
    have h2 : |nuZ z n| ≤ 1 := by
      rw [nuZ_apply, abs_mul]
      have a1 : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have a2 : |Rz z n| ≤ 1 := by
        rw [abs_of_nonneg (Rz_nonneg z n)]; exact Rz_le_one z n
      calc |(μ n : ℝ)| * |Rz z n| ≤ 1 * 1 := mul_le_mul a1 a2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc |nuZ z n| * ‖χ (n : ZMod q)‖ ≤ 1 * 1 := mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have P1 := hasProd_term h1a hma hba hw
  have P2 := hasProd_term h1b hmb hbb hw
  -- os fatores locais
  have e1 : ∀ p : Nat.Primes, ∑' e : ℕ, LSeries.term (fun n : ℕ => χ n * (μ n : ℂ)) w ((p : ℕ) ^ e)
      = 1 - χ ((p : ℕ) : ZMod q) * ((p : ℕ) : ℂ) ^ (-w) := by
    intro p
    rw [tsum_term_primo h1a p.2 (fun e he => ?_) w]
    · simp only [ArithmeticFunction.moebius_apply_prime p.2, cpow_neg]
      push_cast; ring
    · simp only [ArithmeticFunction.moebius_apply_prime_pow p.2 (show e ≠ 0 by omega),
        if_neg (show e ≠ 1 by omega)]
      simp
  have e2 : ∀ p : Nat.Primes,
      ∑' e : ℕ, LSeries.term (fun n : ℕ => ((nuZ z n : ℝ) : ℂ) * χ n) w ((p : ℕ) ^ e)
      = if (((p : ℕ) : ℝ)) ≤ z then 1 else 1 - χ ((p : ℕ) : ZMod q) * ((p : ℕ) : ℂ) ^ (-w) := by
    intro p
    rw [tsum_term_primo h1b p.2 (fun e he => by simp [nuZ_primo_pow p.2 he]) w]
    simp only [nuZ_primo p.2]
    split_ifs
    · simp
    · rw [cpow_neg]; push_cast; ring
  -- o fator finito
  set g' : ℕ → ℂ := fun p => if (p : ℝ) ≤ z then (1 - χ (p : ZMod q) * (p : ℂ) ^ (-w))⁻¹ else 1
    with hg'
  have Pg : HasProd (fun p : Nat.Primes => g' p) (Ez χ z w) := by
    have hout : ∀ b ∉ (Nat.primesBelow (⌊z⌋₊ + 1)).subtype Nat.Prime, g' (b : ℕ) = 1 := by
      intro b hb
      rw [Finset.mem_subtype, Nat.mem_primesBelow] at hb
      have hb' : ⌊z⌋₊ + 1 ≤ (b : ℕ) := by
        by_contra hc; exact hb ⟨by omega, b.2⟩
      have hbz : z < ((b : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one z
        have h2 : ((⌊z⌋₊ + 1 : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hb'
        push_cast at h2
        linarith
      simp only [hg']
      rw [if_neg (not_le.mpr hbz)]
    have h : HasProd (fun p : Nat.Primes => g' p)
        (∏ b ∈ (Nat.primesBelow (⌊z⌋₊ + 1)).subtype Nat.Prime, g' (b : ℕ)) :=
      hasProd_prod_of_ne_finset_one hout
    convert h using 1
    rw [Finset.prod_subtype_eq_prod_filter (f := g'), Finset.filter_true_of_mem
      (fun p hp => (Nat.mem_primesBelow.mp hp).2)]
    unfold Ez
    refine Finset.prod_congr rfl fun p hp => ?_
    have hz0 : 0 ≤ z := by
      obtain ⟨h1, h2⟩ := Nat.mem_primesBelow.mp hp
      have h3 : 0 < ⌊z⌋₊ := by have := h2.two_le; omega
      have := Nat.floor_pos.mp h3
      linarith
    have hpz := (primo_le_z hz0 hp).1
    simp only [hg']
    rw [if_pos hpz]
  have P3 := P1.mul Pg
  have heq : (fun p : Nat.Primes =>
      ∑' e : ℕ, LSeries.term (fun n : ℕ => ((nuZ z n : ℝ) : ℂ) * χ n) w ((p : ℕ) ^ e)) =
      fun p : Nat.Primes =>
        (∑' e : ℕ, LSeries.term (fun n : ℕ => χ n * (μ n : ℂ)) w ((p : ℕ) ^ e)) * g' p := by
    funext p
    rw [e1, e2]
    simp only [hg']
    split_ifs with hpz
    · rw [mul_inv_cancel₀ (fator_ne_zero χ p.2 hw0)]
    · rw [mul_one]
  rw [heq] at P2
  rw [P2.unique P3, mul_comm]

theorem LSeries_nuZ_chi_Zf {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℝ) {w : ℂ}
    (hw : 1 < w.re) :
    LSeries (fun n => ((nuZ z n : ℝ) : ℂ) * χ n) w = Ez χ z w * Zf χ w := by
  rw [LSeries_nuZ_chi χ z hw, Zf_eq_LSeries χ hw]

end H1Lichtman

#print axioms H1Lichtman.LSeries_nuZ_chi
#print axioms H1Lichtman.LSeries_nuZ_chi_Zf
