/-
# Σ_{n ≤ u} μ(n)/n · ln(u/n) → 1   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "tudo que for necessário formalizar e que nós já conseguimos chegar, pode fazer".
  Este arquivo é a primeira peça do termo principal dos mostradores (nota de 25/11,
  vazamento/prova_vazamento.md, seção 4).

DEFINIÇÕES
  parcial a n = Σ_{1 ≤ j ≤ n} a(j)
  Hh M        = Σ_{1 ≤ m ≤ M} 1/m
  Er t        = Hh ⌊t⌋ − ln t − γ            (γ = constante de Euler–Mascheroni)
  mM K        = Σ_{1 ≤ n ≤ K} μ(n)/n
  F1 u        = Σ_{1 ≤ n ≤ u} μ(n)/n · ln(u/n)
  Rr u        = Σ_{1 ≤ n ≤ u} μ(n)/n · Er(u/n)

O QUE ESTÁ PROVADO (sem hipótese)
  * `abel`, `abel_cota`, `telescopio` : soma por partes num intervalo de inteiros.
  * `soma_hiperbole` : Σ_{d ≤ N} Σ_{u·v = d} φ(u,v) = Σ_{v ≤ N} Σ_{u ≤ N/v} φ(u,v).
  * `identidade_harmonica` : Σ_{v ≤ N} μ(v)/v · Hh(⌊N/v⌋) = 1.
  * `decomposicao` : F1 u + γ·mM ⌊u⌋ + Rr u = 1 para u ≥ 1.
  * `Rr_tendsto` : Rr u → 0 quando u → ∞.
  * `F1_limitada` : existe C com |F1 u| ≤ C para todo u real.
  * `F1_tendsto` : F1 u → 1 quando u → ∞.

DE ONDE VEM O QUE É USADO
  * `ArithmeticFunction.tendsto_sum_Icc_moebius_div_zero` (PaperLib, módulo
    PaperLib.NumberTheory.LSeries.MoebiusDirichlet; axiomas padrão): Σ_{m ≤ K} μ(m)/m → 0.
  * Mathlib: constante de Euler–Mascheroni com as duas desigualdades de `harmonic`.
-/
import PaperLib.NumberTheory.LSeries.MoebiusDirichlet
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

open Filter

namespace MostradoresEHLonga

local notation "μ" => ArithmeticFunction.moebius

/-! ## 1. Soma por partes num intervalo de inteiros -/

/-- Soma parcial a partir de 1. -/
def parcial (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 n, a j

theorem parcial_zero (a : ℕ → ℝ) : parcial a 0 = 0 := by
  unfold parcial
  simp

theorem parcial_succ (a : ℕ → ℝ) (n : ℕ) : parcial a (n + 1) = parcial a n + a (n + 1) := by
  unfold parcial
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

/-- **Soma por partes.** -/
theorem abel (a c : ℕ → ℝ) (n₀ n₁ : ℕ) (h : n₀ ≤ n₁) :
    ∑ n ∈ Finset.Ioc n₀ n₁, a n * c n
      = parcial a n₁ * c (n₁ + 1) - parcial a n₀ * c (n₀ + 1)
        - ∑ n ∈ Finset.Ioc n₀ n₁, parcial a n * (c (n + 1) - c n) := by
  induction n₁, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm, Finset.sum_Ioc_succ_top hm, ih, parcial_succ]
    ring

/-- Soma telescópica. -/
theorem telescopio (f : ℕ → ℝ) (n₀ n₁ : ℕ) (h : n₀ ≤ n₁) :
    ∑ n ∈ Finset.Ioc n₀ n₁, (f (n + 1) - f n) = f (n₁ + 1) - f (n₀ + 1) := by
  induction n₁, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm, ih]
    ring

/-- Cota da soma por partes quando as somas parciais são limitadas por `M` no intervalo. -/
theorem abel_cota (a c : ℕ → ℝ) (n₀ n₁ : ℕ) (h : n₀ ≤ n₁) (M : ℝ)
    (hM : ∀ n, n₀ ≤ n → n ≤ n₁ → |parcial a n| ≤ M) :
    |∑ n ∈ Finset.Ioc n₀ n₁, a n * c n|
      ≤ M * (|c (n₁ + 1)| + |c (n₀ + 1)| + ∑ n ∈ Finset.Ioc n₀ n₁, |c (n + 1) - c n|) := by
  rw [abel a c n₀ n₁ h]
  have h1 : |parcial a n₁ * c (n₁ + 1)| ≤ M * |c (n₁ + 1)| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM n₁ h le_rfl) (abs_nonneg _)
  have h2 : |parcial a n₀ * c (n₀ + 1)| ≤ M * |c (n₀ + 1)| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM n₀ le_rfl h) (abs_nonneg _)
  have h3 : |∑ n ∈ Finset.Ioc n₀ n₁, parcial a n * (c (n + 1) - c n)|
      ≤ M * ∑ n ∈ Finset.Ioc n₀ n₁, |c (n + 1) - c n| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [abs_mul]
    have hn' := Finset.mem_Ioc.mp hn
    exact mul_le_mul_of_nonneg_right (hM n hn'.1.le hn'.2) (abs_nonneg _)
  have b1 := abs_le.mp h1
  have b2 := abs_le.mp h2
  have b3 := abs_le.mp h3
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

theorem Icc_um (K : ℕ) : Finset.Icc 1 K = Finset.Ioc 0 K := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

/-! ## 2. A soma na hipérbole -/

/-- Troca da soma sobre `d ≤ N` e fatorações `u·v = d` pela soma sobre `v ≤ N`, `u ≤ N/v`. -/
theorem soma_hiperbole (φ : ℕ → ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ∑ x ∈ d.divisorsAntidiagonal, φ x.1 x.2
      = ∑ v ∈ Finset.Icc 1 N, ∑ u ∈ Finset.Icc 1 (N / v), φ u v := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.2.2, x.2.1⟩) (fun y => ⟨y.2 * y.1, (y.2, y.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, u, v⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    obtain ⟨⟨hd1, hdN⟩, huv, hd0⟩ := hx
    have hu : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · rw [h, zero_mul] at huv; omega
      · exact h
    have hv : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with h | h
      · rw [h, mul_zero] at huv; omega
      · exact h
    have hvd : v ≤ d := by
      rw [← huv]; exact Nat.le_mul_of_pos_left v hu
    refine ⟨⟨hv, hvd.trans hdN⟩, hu, ?_⟩
    rw [Nat.le_div_iff_mul_le hv, huv]
    exact hdN
  · rintro ⟨v, u⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
    obtain ⟨⟨hv1, hvN⟩, hu1, huN⟩ := hy
    have huv : u * v ≤ N := (Nat.le_div_iff_mul_le hv1).mp huN
    have hpos : 0 < u * v := Nat.mul_pos hu1 hv1
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_Icc.mpr ⟨hpos, huv⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.pos_iff_ne_zero.mp hpos⟩⟩
  · rintro ⟨d, u, v⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨_, huv, _⟩ := hx
    subst huv
    rfl
  · rintro ⟨v, u⟩ _
    rfl
  · rintro ⟨d, u, v⟩ _
    rfl

/-- `Σ_{u·v = d} μ(v)` vale 1 se `d = 1` e 0 se não. -/
theorem soma_mu_divisores (d : ℕ) :
    ∑ x ∈ d.divisorsAntidiagonal, ((μ x.2 : ℤ) : ℝ) = if d = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℝ => F d)
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have hx1 : x.1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hx'
    exact hx'.2 hx'.1.symm
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx1,
    ArithmeticFunction.intCoe_apply]

/-! ## 3. Números harmônicos e a constante de Euler–Mascheroni -/

/-- Número harmônico, em ℝ. -/
noncomputable def Hh (M : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 M, ((m : ℝ))⁻¹

theorem Hh_eq_harmonic (M : ℕ) : Hh M = ((harmonic M : ℚ) : ℝ) := by
  simp only [Hh, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem Hh_nonneg (M : ℕ) : 0 ≤ Hh M :=
  Finset.sum_nonneg fun m _ => inv_nonneg.mpr (Nat.cast_nonneg m)

theorem Hh_mono {a b : ℕ} (h : a ≤ b) : Hh a ≤ Hh b := by
  unfold Hh
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
    (fun i _ _ => inv_nonneg.mpr (Nat.cast_nonneg i))

theorem Hh_le (M : ℕ) : Hh M ≤ M := by
  unfold Hh
  calc ∑ m ∈ Finset.Icc 1 M, ((m : ℝ))⁻¹ ≤ ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        exact inv_le_one_of_one_le₀ h1
    _ = M := by simp

theorem Hh_gamma {m : ℕ} (hm : 1 ≤ m) :
    Real.log m + Real.eulerMascheroniConstant < Hh m ∧
    Hh m < Real.log ((m : ℝ) + 1) + Real.eulerMascheroniConstant := by
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
  rw [Real.eulerMascheroniSeq] at h1
  rw [Real.eulerMascheroniSeq', ite_eq_right (by omega : ¬ m = 0)] at h2
  rw [Hh_eq_harmonic]
  constructor <;> linarith

/-- O resto `E(t) = H(⌊t⌋) − ln t − γ`. -/
noncomputable def Er (t : ℝ) : ℝ := Hh ⌊t⌋₊ - Real.log t - Real.eulerMascheroniConstant

theorem Er_abs {t : ℝ} (ht : 1 ≤ t) : |Er t| ≤ 1 / (⌊t⌋₊ : ℝ) := by
  have hm : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  obtain ⟨h1, h2⟩ := Hh_gamma hm
  have hmpos : (0 : ℝ) < ⌊t⌋₊ := by exact_mod_cast hm
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hlt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have hl1 : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t := Real.log_le_log hmpos hfl
  have hl2 : Real.log t ≤ Real.log ((⌊t⌋₊ : ℝ) + 1) := Real.log_le_log (by linarith) hlt.le
  have hl3 : Real.log ((⌊t⌋₊ : ℝ) + 1) - Real.log (⌊t⌋₊ : ℝ) ≤ 1 / (⌊t⌋₊ : ℝ) := by
    rw [← Real.log_div (by positivity) hmpos.ne']
    have e : ((⌊t⌋₊ : ℝ) + 1) / (⌊t⌋₊ : ℝ) = 1 + 1 / (⌊t⌋₊ : ℝ) := by
      field_simp
    rw [e]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (⌊t⌋₊ : ℝ) by positivity)
    linarith
  unfold Er
  rw [abs_le]
  constructor <;> linarith

/-! ## 4. A identidade exata -/

/-- **Identidade exata**: `Σ_{v ≤ N} μ(v)/v · H(⌊N/v⌋) = 1`. -/
theorem identidade_harmonica {N : ℕ} (hN : 1 ≤ N) :
    ∑ v ∈ Finset.Icc 1 N, ((μ v : ℤ) : ℝ) / v * Hh (N / v) = 1 := by
  have hL : ∑ d ∈ Finset.Icc 1 N, ∑ x ∈ d.divisorsAntidiagonal,
      ((x.1 : ℝ))⁻¹ * (((μ x.2 : ℤ) : ℝ) / x.2) = 1 := by
    have hd : ∀ d ∈ Finset.Icc 1 N, ∑ x ∈ d.divisorsAntidiagonal,
        ((x.1 : ℝ))⁻¹ * (((μ x.2 : ℤ) : ℝ) / x.2) = if d = 1 then 1 else 0 := by
      intro d _
      have e : ∀ x ∈ d.divisorsAntidiagonal,
          ((x.1 : ℝ))⁻¹ * (((μ x.2 : ℤ) : ℝ) / x.2) = ((d : ℝ))⁻¹ * ((μ x.2 : ℤ) : ℝ) := by
        intro x hx
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have hd' : (d : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by
          rw [← hx'.1]
          exact Nat.cast_mul _ _
        rw [hd', mul_inv]
        ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, soma_mu_divisores]
      split_ifs with h1
      · rw [h1]; simp
      · simp
    rw [Finset.sum_congr rfl hd]
    simp [Finset.mem_Icc, hN]
  calc ∑ v ∈ Finset.Icc 1 N, ((μ v : ℤ) : ℝ) / v * Hh (N / v)
      = ∑ v ∈ Finset.Icc 1 N, ∑ u ∈ Finset.Icc 1 (N / v),
          ((u : ℝ))⁻¹ * (((μ v : ℤ) : ℝ) / v) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        unfold Hh
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ x ∈ d.divisorsAntidiagonal,
          ((x.1 : ℝ))⁻¹ * (((μ x.2 : ℤ) : ℝ) / x.2) :=
        (soma_hiperbole (fun u v => ((u : ℝ))⁻¹ * (((μ v : ℤ) : ℝ) / v)) N).symm
    _ = 1 := hL

/-! ## 5. As somas `mM`, `F1`, `Rr` -/

/-- `m(K) = Σ_{n ≤ K} μ(n)/n`. -/
noncomputable def mM (K : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 K, ((μ n : ℤ) : ℝ) / n

/-- `F₁(u) = Σ_{n ≤ u} μ(n)/n · ln(u/n)`. -/
noncomputable def F1 (u : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ((μ n : ℤ) : ℝ) / n * Real.log (u / n)

/-- `R(u) = Σ_{n ≤ u} μ(n)/n · E(u/n)`. -/
noncomputable def Rr (u : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ((μ n : ℤ) : ℝ) / n * Er (u / n)

/-- **Decomposição**: `F₁(u) + γ·m(⌊u⌋) + R(u) = 1`. -/
theorem decomposicao {u : ℝ} (hu : 1 ≤ u) :
    F1 u + Real.eulerMascheroniConstant * mM ⌊u⌋₊ + Rr u = 1 := by
  have hK : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu)
  rw [← identidade_harmonica hK]
  unfold F1 Rr mM
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : ⌊u / (n : ℝ)⌋₊ = ⌊u⌋₊ / n := Nat.floor_div_natCast u n
  unfold Er
  rw [e]
  ring

theorem mM_tendsto : Tendsto mM atTop (nhds 0) := by
  have h := ArithmeticFunction.tendsto_sum_Icc_moebius_div_zero
  have h2 := (Complex.continuous_re.tendsto 0).comp h
  simp only [Complex.zero_re] at h2
  refine h2.congr fun K => ?_
  simp only [Function.comp, mM]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : ((((μ n : ℤ) : ℝ) / (n : ℝ) : ℝ) : ℂ) = ((μ n : ℤ) : ℂ) / (n : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
  rw [← e, Complex.ofReal_re]

theorem mM_limitada : ∃ C : ℝ, 0 ≤ C ∧ ∀ K, |mM K| ≤ C := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto mM mM_tendsto).exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun K => ?_⟩
  have := hC (mM K) ⟨K, rfl⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-! ## 6. Cotas de `Rr` -/

theorem termo_Rr {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊u⌋₊) :
    |((μ n : ℤ) : ℝ) / n * Er (u / n)| ≤ 2 / u := by
  obtain ⟨hn1, hnK⟩ := Finset.mem_Icc.mp hn
  have hupos : 0 < u := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnu : (n : ℝ) ≤ u := (Nat.le_floor_iff hupos.le).mp hnK
  have ht : 1 ≤ u / n := by
    rw [le_div_iff₀ hnpos]; linarith
  have hE := Er_abs ht
  have hfl : 1 ≤ ⌊u / (n : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have hfl' : (1 : ℝ) ≤ ⌊u / (n : ℝ)⌋₊ := by exact_mod_cast hfl
  have hhalf : u / n / 2 ≤ (⌊u / (n : ℝ)⌋₊ : ℝ) := by
    have h1 : u / n < (⌊u / (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hmu : |((μ n : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hpos2 : 0 < u / n / 2 := by positivity
  rw [abs_mul, abs_div, abs_of_pos hnpos]
  calc |((μ n : ℤ) : ℝ)| / n * |Er (u / n)|
      ≤ 1 / n * (1 / (⌊u / (n : ℝ)⌋₊ : ℝ)) := by
        apply mul_le_mul _ hE (abs_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_right hmu hnpos.le
    _ ≤ 1 / n * (1 / (u / n / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact one_div_le_one_div_of_le hpos2 hhalf
    _ = 2 / u := by
        field_simp

theorem Rr_cota {u : ℝ} (hu : 1 ≤ u) : |Rr u| ≤ 2 := by
  have hupos : 0 < u := by linarith
  unfold Rr
  calc |∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ((μ n : ℤ) : ℝ) / n * Er (u / n)|
      ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, |((μ n : ℤ) : ℝ) / n * Er (u / n)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊u⌋₊, 2 / u := Finset.sum_le_sum fun n hn => termo_Rr hu hn
    _ = ⌊u⌋₊ * (2 / u) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp
    _ ≤ u * (2 / u) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hupos.le) (by positivity)
    _ = 2 := by
        field_simp

/-- O valor de `Er` logo acima de `⌊u⌋`. -/
theorem Er_acima {u : ℝ} (hu : 1 ≤ u) : |Er (u / ((⌊u⌋₊ + 1 : ℕ) : ℝ))| ≤ 2 := by
  have hupos : 0 < u := by linarith
  have hK1 : (0 : ℝ) < ((⌊u⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have hlt : u < ((⌊u⌋₊ + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one u
    push_cast
    exact this
  have hfl : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hupos.le
  have ht1 : u / ((⌊u⌋₊ + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hK1]; exact hlt
  have htpos : 0 < u / ((⌊u⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have hfloor : ⌊u / ((⌊u⌋₊ + 1 : ℕ) : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr ht1
  have hhalf : 1 / 2 ≤ u / ((⌊u⌋₊ + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hK1]
    push_cast
    linarith
  have hlog_le : Real.log (u / ((⌊u⌋₊ + 1 : ℕ) : ℝ)) ≤ 0 := Real.log_nonpos htpos.le ht1.le
  have hlog_ge : -1 ≤ Real.log (u / ((⌊u⌋₊ + 1 : ℕ) : ℝ)) := by
    have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (u / ((⌊u⌋₊ + 1 : ℕ) : ℝ)) :=
      Real.log_le_log (by norm_num) hhalf
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hg0 : 0 < Real.eulerMascheroniConstant := by
    have := Real.one_half_lt_eulerMascheroniConstant; linarith
  have hg1 : Real.eulerMascheroniConstant < 1 := by
    have := Real.eulerMascheroniConstant_lt_two_thirds; linarith
  unfold Er
  rw [hfloor]
  have hH0 : Hh 0 = 0 := by unfold Hh; simp
  rw [hH0, abs_le]
  constructor <;> linarith

/-- `|Er(u/n)| ≤ 2` para `1 ≤ n ≤ ⌊u⌋ + 1`. -/
theorem Er_dois {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ ⌊u⌋₊ + 1) :
    |Er (u / (n : ℝ))| ≤ 2 := by
  have hupos : 0 < u := by linarith
  rcases Nat.lt_or_ge n (⌊u⌋₊ + 1) with h | h
  · have hnK : n ≤ ⌊u⌋₊ := by omega
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hnu : (n : ℝ) ≤ u := (Nat.le_floor_iff hupos.le).mp hnK
    have ht : 1 ≤ u / n := by
      rw [le_div_iff₀ hnpos]; linarith
    have hE := Er_abs ht
    have hfl : 1 ≤ ⌊u / (n : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast ht)
    have hfl' : (1 : ℝ) ≤ ⌊u / (n : ℝ)⌋₊ := by exact_mod_cast hfl
    have : 1 / (⌊u / (n : ℝ)⌋₊ : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hfl'
    linarith
  · have e : n = ⌊u⌋₊ + 1 := by omega
    rw [e]
    exact Er_acima hu

/-- Variação de `n ↦ Er(u/n)` num passo. -/
theorem Er_passo {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn1 : 1 ≤ n) :
    |Er (u / ((n + 1 : ℕ) : ℝ)) - Er (u / (n : ℝ))|
      ≤ (Hh (⌊u⌋₊ / n) - Hh (⌊u⌋₊ / (n + 1)))
        + (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
  have hupos : 0 < u := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have e1 : ⌊u / ((n + 1 : ℕ) : ℝ)⌋₊ = ⌊u⌋₊ / (n + 1) := Nat.floor_div_natCast u (n + 1)
  have e2 : ⌊u / (n : ℝ)⌋₊ = ⌊u⌋₊ / n := Nat.floor_div_natCast u n
  have hH : Hh (⌊u⌋₊ / (n + 1)) ≤ Hh (⌊u⌋₊ / n) :=
    Hh_mono (Nat.div_le_div_left (Nat.le_succ n) hn1)
  have hlog : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log hnpos (by push_cast; linarith)
  have l1 : Real.log (u / ((n + 1 : ℕ) : ℝ)) = Real.log u - Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_div hupos.ne' hn1pos.ne'
  have l2 : Real.log (u / (n : ℝ)) = Real.log u - Real.log (n : ℝ) :=
    Real.log_div hupos.ne' hnpos.ne'
  unfold Er
  rw [e1, e2, l1, l2, abs_le]
  constructor <;> linarith

/-- **Cota fina de `Rr`** (argumento de Axer). -/
theorem Rr_cota_fina (T : ℕ) (hT : 1 ≤ T) (δ : ℝ) (K₀ : ℕ)
    (hδ : ∀ n, K₀ ≤ n → |mM n| ≤ δ) {u : ℝ} (hu : (T : ℝ) * (K₀ + 1) ≤ u) :
    |Rr u| ≤ 2 / T + δ * (4 + 3 * T) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg K₀
  have hu1 : 1 ≤ u := by nlinarith
  have hupos : 0 < u := by linarith
  set K := ⌊u⌋₊ with hKdef
  set n₀ := ⌊u / (T : ℝ)⌋₊ with hn₀def
  have hn₀K : n₀ ≤ K := Nat.floor_le_floor (div_le_self hupos.le hT1)
  have hK₀n₀ : K₀ ≤ n₀ := by
    apply Nat.le_floor
    rw [le_div_iff₀ hTpos]
    nlinarith
  have hn₀le : (n₀ : ℝ) ≤ u / T := Nat.floor_le (by positivity)
  have hn₀lt : u / T < (n₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hKle : (K : ℝ) ≤ u := Nat.floor_le hupos.le
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ K₀ le_rfl)
  -- a soma se parte em `n ≤ n₀` e `n₀ < n ≤ K`
  have hsplit : Rr u = ∑ n ∈ Finset.Ioc 0 n₀, ((μ n : ℤ) : ℝ) / n * Er (u / n)
      + ∑ n ∈ Finset.Ioc n₀ K, ((μ n : ℤ) : ℝ) / n * Er (u / n) := by
    unfold Rr
    rw [← hKdef, Icc_um, Finset.sum_Ioc_consecutive _ (Nat.zero_le n₀) hn₀K]
  -- parte A
  have hA : |∑ n ∈ Finset.Ioc 0 n₀, ((μ n : ℤ) : ℝ) / n * Er (u / n)| ≤ 2 / T := by
    calc |∑ n ∈ Finset.Ioc 0 n₀, ((μ n : ℤ) : ℝ) / n * Er (u / n)|
        ≤ ∑ n ∈ Finset.Ioc 0 n₀, |((μ n : ℤ) : ℝ) / n * Er (u / n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Ioc 0 n₀, 2 / u := by
          refine Finset.sum_le_sum fun n hn => termo_Rr hu1 ?_
          have hn' := Finset.mem_Ioc.mp hn
          exact Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.trans hn₀K⟩
      _ = n₀ * (2 / u) := by
          rw [Finset.sum_const, Nat.card_Ioc]
          simp
      _ ≤ u / T * (2 / u) := mul_le_mul_of_nonneg_right hn₀le (by positivity)
      _ = 2 / T := by
          field_simp
  -- parte B
  have hpar : ∀ n, parcial (fun n => ((μ n : ℤ) : ℝ) / n) n = mM n := fun n => rfl
  have hB0 := abel_cota (fun n => ((μ n : ℤ) : ℝ) / n) (fun n => Er (u / (n : ℝ))) n₀ K hn₀K δ
    (fun n hn _ => by rw [hpar]; exact hδ n (hK₀n₀.trans hn))
  have hc1 : |Er (u / ((K + 1 : ℕ) : ℝ))| ≤ 2 := Er_acima hu1
  have hc2 : |Er (u / ((n₀ + 1 : ℕ) : ℝ))| ≤ 2 :=
    Er_dois hu1 (Nat.succ_le_succ (Nat.zero_le n₀)) (Nat.succ_le_succ hn₀K)
  have hvar : ∑ n ∈ Finset.Ioc n₀ K, |Er (u / ((n + 1 : ℕ) : ℝ)) - Er (u / (n : ℝ))|
      ≤ 3 * T := by
    have hstep : ∀ n ∈ Finset.Ioc n₀ K,
        |Er (u / ((n + 1 : ℕ) : ℝ)) - Er (u / (n : ℝ))|
          ≤ (-Hh (K / (n + 1)) - -Hh (K / n))
            + (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
      intro n hn
      have hn' := Finset.mem_Ioc.mp hn
      have := Er_passo hu1 (show 1 ≤ n by omega)
      linarith
    have t1 : ∑ n ∈ Finset.Ioc n₀ K, (-Hh (K / (n + 1)) - -Hh (K / n))
        = -Hh (K / (K + 1)) - -Hh (K / (n₀ + 1)) :=
      telescopio (fun n : ℕ => -Hh (K / n)) n₀ K hn₀K
    have t2 : ∑ n ∈ Finset.Ioc n₀ K, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
        = Real.log ((K + 1 : ℕ) : ℝ) - Real.log ((n₀ + 1 : ℕ) : ℝ) :=
      telescopio (fun n : ℕ => Real.log (n : ℝ)) n₀ K hn₀K
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_add_distrib, t1, t2]
    -- H(K/(n₀+1)) ≤ T
    have hdiv : K / (n₀ + 1) ≤ T := by
      apply Nat.div_le_of_le_mul
      have h1 : (K : ℝ) < ((n₀ + 1 : ℕ) : ℝ) * T := by
        have h2 : u < ((n₀ : ℝ) + 1) * T := by
          rw [div_lt_iff₀ hTpos] at hn₀lt; exact hn₀lt
        push_cast
        linarith
      have h3 : K < (n₀ + 1) * T := by exact_mod_cast h1
      exact h3.le
    have hH1 : Hh (K / (n₀ + 1)) ≤ T := (Hh_mono hdiv).trans (Hh_le T)
    have hH2 : 0 ≤ Hh (K / (K + 1)) := Hh_nonneg _
    -- ln((K+1)/(n₀+1)) ≤ 2T
    have hn₀1 : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by positivity
    have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have hlog : Real.log ((K + 1 : ℕ) : ℝ) - Real.log ((n₀ + 1 : ℕ) : ℝ) ≤ 2 * T := by
      rw [← Real.log_div hK1.ne' hn₀1.ne']
      have hq : ((K + 1 : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ) ≤ 2 * T := by
        rw [div_le_iff₀ hn₀1]
        have h2 : u < ((n₀ : ℝ) + 1) * T := by
          rw [div_lt_iff₀ hTpos] at hn₀lt; exact hn₀lt
        push_cast
        nlinarith
      have hqpos : 0 < ((K + 1 : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ) := by positivity
      have := Real.log_le_sub_one_of_pos hqpos
      linarith
    linarith
  have hB : |∑ n ∈ Finset.Ioc n₀ K, ((μ n : ℤ) : ℝ) / n * Er (u / n)| ≤ δ * (4 + 3 * T) := by
    refine hB0.trans ?_
    apply mul_le_mul_of_nonneg_left _ hδ0
    linarith
  rw [hsplit]
  have a1 := abs_le.mp hA
  have a2 := abs_le.mp hB
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- **`Rr u → 0`.** -/
theorem Rr_tendsto : Tendsto Rr atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := exists_nat_gt (4 / ε)
  have hTpos : (0 : ℝ) < T := lt_trans (by positivity) hT
  have hT1 : 1 ≤ T := by exact_mod_cast hTpos
  have hden : (0 : ℝ) < 2 * (4 + 3 * T) := by positivity
  have hδpos : 0 < ε / (2 * (4 + 3 * T)) := div_pos hε hden
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp mM_tendsto (ε / (2 * (4 + 3 * T))) hδpos
  refine ⟨(T : ℝ) * (K₀ + 1), fun u hu => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have h := Rr_cota_fina T hT1 (ε / (2 * (4 + 3 * T))) K₀ (fun n hn => by
    have := hK₀ n hn
    rw [Real.dist_eq, sub_zero] at this
    exact this.le) hu
  have h1 : 2 / (T : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hTpos]
    have := (div_lt_iff₀ hε).mp hT
    nlinarith
  have h2 : ε / (2 * (4 + 3 * T)) * (4 + 3 * T) = ε / 2 := by
    field_simp
  linarith

/-! ## 7. `F1` é limitada e tende a 1 -/

theorem F1_zero_abaixo {u : ℝ} (hu : u < 1) : F1 u = 0 := by
  unfold F1
  rw [Nat.floor_eq_zero.mpr hu]
  simp

/-- **`F₁` é limitada.** -/
theorem F1_limitada : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |F1 u| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := mM_limitada
  refine ⟨3 + C, by linarith, fun u => ?_⟩
  by_cases hu : 1 ≤ u
  · have h := decomposicao hu
    have h1 := abs_le.mp (Rr_cota hu)
    have h2 := hC ⌊u⌋₊
    have hg0 : 0 ≤ Real.eulerMascheroniConstant := by
      have := Real.one_half_lt_eulerMascheroniConstant; linarith
    have hg1 : Real.eulerMascheroniConstant ≤ 1 := by
      have := Real.eulerMascheroniConstant_lt_two_thirds; linarith
    have h3 : |Real.eulerMascheroniConstant * mM ⌊u⌋₊| ≤ C := by
      rw [abs_mul, abs_of_nonneg hg0]
      calc Real.eulerMascheroniConstant * |mM ⌊u⌋₊| ≤ 1 * C :=
            mul_le_mul hg1 h2 (abs_nonneg _) (by norm_num)
        _ = C := one_mul C
    have h3' := abs_le.mp h3
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h3'.1, h3'.2]
  · rw [F1_zero_abaixo (not_le.mp hu), abs_zero]
    linarith

/-- **`F₁(u) → 1`.** -/
theorem F1_tendsto : Tendsto F1 atTop (nhds 1) := by
  have h1 : Tendsto (fun u : ℝ => mM ⌊u⌋₊) atTop (nhds 0) :=
    mM_tendsto.comp tendsto_nat_floor_atTop
  have h3 : Tendsto (fun u : ℝ => 1 - Real.eulerMascheroniConstant * mM ⌊u⌋₊ - Rr u) atTop
      (nhds (1 - Real.eulerMascheroniConstant * 0 - 0)) :=
    (tendsto_const_nhds.sub (h1.const_mul _)).sub Rr_tendsto
  simp only [mul_zero, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have := decomposicao hu
  linarith

end MostradoresEHLonga

#print axioms MostradoresEHLonga.abel
#print axioms MostradoresEHLonga.soma_hiperbole
#print axioms MostradoresEHLonga.identidade_harmonica
#print axioms MostradoresEHLonga.decomposicao
#print axioms MostradoresEHLonga.Rr_tendsto
#print axioms MostradoresEHLonga.F1_limitada
#print axioms MostradoresEHLonga.F1_tendsto
