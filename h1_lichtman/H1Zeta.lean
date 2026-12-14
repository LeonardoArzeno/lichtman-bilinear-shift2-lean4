/-
# As somas Σ_{N<n≤2N} n^{−iu}   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo é o Lema 5.1 de Lü–Wang–Wu
  (arXiv 2610.20242) e a estimativa (5.10), na forma usada na energia de N: cotas para
  gram (N, 2N] u = Σ_{N<n≤2N} n^{−iu}.

DEFINIÇÕES
  fase u n   = −u·log n/(2π)   (então n^{−iu} = e(fase u n)).
  lamk k N u = (u/2π)·(k − 1)!/(2N)^k   (a escala da k-ésima derivada de fase u em [N, 2N]).
  sup k N    = 2π·(2N)^k·N^{−1/2}/(k − 1)!   (até onde o k-ésimo teste dá ganho).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `gram_KL`        : 0 < u ≤ πN ⟹ |gram u| ≤ 1 + 4πN/u           (Kusmin–Landau, PaperLib).
  * `gram_kth`       : 2 ≤ k, 0 < u ⟹ teste da k-ésima derivada de van der Corput (PaperLib,
                       Titchmarsh Thm 5.13) para a fase u·log n.
  * `gram_potencia`  : 2 ≤ k, N ≥ 1, N^{−3/2} ≤ lamk ≤ N^{−1/2} ⟹ |gram u| ≤ 114·2^k·N^{1 − 2^{−(k+1)}}.
  * `gram_grande`    : N ≥ 64, 2 ≤ K, πN ≤ u ≤ sup K N ⟹ |gram u| ≤ 114·2^K·N^{1 − 2^{−(K+1)}}.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas; Kusmin–Landau e o teste da k-ésima derivada são teoremas do PaperLib
    (`CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau`, `CircleMethod.norm_sum_Ioc_floor_stdExp_le_kth_deriv`).
-/
import H1Dualidade
import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import PaperLib.NumberTheory.ExponentialSum.HigherDerivativeTest
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-! ## 1. A fase -/

/-- `fase u n = −u log n / (2π)`. -/
noncomputable def faseZ (u : ℝ) (n : ℕ) : ℝ := -(u * Real.log n) / (2 * Real.pi)

theorem en_eq_stdExp (n : ℕ) (u : ℝ) : en n u = CircleMethod.stdExp (faseZ u n) := by
  rw [CircleMethod.stdExp_def, en, faseZ]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem gram_eq_stdExp (N : ℕ) (u : ℝ) :
    gram (Ioc N (2 * N)) u = ∑ n ∈ Ioc N (2 * N), CircleMethod.stdExp (faseZ u n) := by
  unfold gram
  exact Finset.sum_congr rfl fun n _ => en_eq_stdExp n u

/-! ## 2. Kusmin–Landau -/

theorem log_succ_sub_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ≤ 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_div (by positivity) hn0.ne']
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / n by positivity)
  have e : ((n + 1 : ℕ) : ℝ) / n - 1 = 1 / n := by push_cast; field_simp; ring
  linarith

theorem log_succ_sub_ge {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_div (by positivity) hn0.ne']
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / n by positivity)
  have e : 1 - (((n + 1 : ℕ) : ℝ) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by
    rw [inv_div]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  linarith

theorem faseZ_dif (u : ℝ) (n : ℕ) :
    faseZ u (n + 1) - faseZ u n
      = -(u / (2 * Real.pi)) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) := by
  unfold faseZ; ring

theorem log_dif_anti {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂) :
    Real.log ((n₂ + 1 : ℕ) : ℝ) - Real.log n₂ ≤ Real.log ((n₁ + 1 : ℕ) : ℝ) - Real.log n₁ := by
  have hn1 : (0 : ℝ) < n₁ := by exact_mod_cast h1
  have hn2 : (0 : ℝ) < n₂ := by
    have : (1 : ℝ) ≤ n₂ := by exact_mod_cast h1.trans h12
    linarith
  rw [← Real.log_div (by positivity) hn2.ne', ← Real.log_div (by positivity) hn1.ne']
  apply Real.log_le_log (by positivity)
  have h12' : (n₁ : ℝ) ≤ n₂ := by exact_mod_cast h12
  push_cast
  rw [div_le_div_iff₀ hn2 hn1]
  nlinarith

/-- **Kusmin–Landau** para `Σ_{N<n≤2N} n^{−iu}`, `0 < u ≤ πN`. -/
theorem gram_KL {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : 0 < u) (huN : u ≤ Real.pi * N) :
    ‖gram (Ioc N (2 * N)) u‖ ≤ 1 + 4 * Real.pi * N / u := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  set θ : ℝ := u / (4 * Real.pi * N) with hθdef
  have hθ0 : 0 < θ := by positivity
  have hθ4 : θ ≤ 1 / 4 := by
    rw [hθdef, div_le_iff₀ (by positivity)]; nlinarith
  have hrange : ∀ n ∈ Finset.Ico (N + 1) (2 * N),
      ((-1 : ℤ) : ℝ) + θ ≤ faseZ u (n + 1) - faseZ u n ∧
        faseZ u (n + 1) - faseZ u n ≤ ((-1 : ℤ) : ℝ) + 1 - θ := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hn1 : 1 ≤ n := by omega
    have hnr : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn.1
    have hn2 : (n : ℝ) + 1 ≤ 2 * N := by
      have : n + 1 ≤ 2 * N := by omega
      exact_mod_cast this
    have hd1 := log_succ_sub_le hn1
    have hd2 := log_succ_sub_ge hn1
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn1
    set d := Real.log ((n + 1 : ℕ) : ℝ) - Real.log n
    have hc : 0 < u / (2 * Real.pi) := by positivity
    rw [faseZ_dif]
    simp only [Int.cast_neg, Int.cast_one]
    constructor
    · -- −1 + θ ≤ −(u/2π) d: d ≤ 1/n ≤ 1/N e u/(2πN) ≤ 1/2
      have hdN : d ≤ 1 / N := hd1.trans (one_div_le_one_div_of_le hN0 (by linarith))
      have h1 : u / (2 * Real.pi) * d ≤ u / (2 * Real.pi) * (1 / N) :=
        mul_le_mul_of_nonneg_left hdN hc.le
      have h2 : u / (2 * Real.pi) * (1 / N) ≤ 1 / 2 := by
        rw [div_mul_div_comm, mul_one, div_le_iff₀ (by positivity)]; nlinarith
      linarith
    · -- −(u/2π) d ≤ −θ: d ≥ 1/(n+1) ≥ 1/(2N)
      have hdN : 1 / (2 * (N : ℝ)) ≤ d :=
        (one_div_le_one_div_of_le (by positivity) hn2).trans hd2
      have h1 : u / (2 * Real.pi) * (1 / (2 * (N : ℝ))) ≤ u / (2 * Real.pi) * d :=
        mul_le_mul_of_nonneg_left hdN hc.le
      have e : u / (2 * Real.pi) * (1 / (2 * (N : ℝ))) = θ := by
        rw [hθdef]; field_simp; ring
      linarith
  have hmono : (∀ n₁ ∈ Finset.Ico (N + 1) (2 * N), ∀ n₂ ∈ Finset.Ico (N + 1) (2 * N),
      n₁ ≤ n₂ → faseZ u (n₁ + 1) - faseZ u n₁ ≤ faseZ u (n₂ + 1) - faseZ u n₂) := by
    intro n₁ hn₁ n₂ _ h12
    rw [Finset.mem_Ico] at hn₁
    rw [faseZ_dif, faseZ_dif]
    have hc : 0 < u / (2 * Real.pi) := by positivity
    have := log_dif_anti (by omega : 1 ≤ n₁) h12
    nlinarith
  have hKL := CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (M := N) (N := 2 * N)
    (φ := faseZ u) (k := -1) (θ := θ) hθ0 (by linarith) hrange (Or.inl hmono)
  rw [gram_eq_stdExp]
  refine hKL.trans (le_of_eq ?_)
  rw [hθdef]; field_simp

/-! ## 3. O teste da k-ésima derivada -/

/-- A escala da k-ésima derivada. -/
noncomputable def lamk (k N : ℕ) (u : ℝ) : ℝ :=
  u / (2 * Real.pi) * (Nat.factorial (k - 1) : ℝ) / (2 * (N : ℝ)) ^ k

theorem iteratedDeriv_log {k : ℕ} (hk : 1 ≤ k) {x : ℝ} :
    iteratedDeriv k Real.log x = (-1) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * x ^ (-1 - ((k - 1 : ℕ) : ℤ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [iteratedDeriv_succ', Real.deriv_log', iteratedDeriv_eq_iterate, iter_deriv_inv]
  simp

theorem abs_iteratedDeriv_fase {k : ℕ} (hk : 1 ≤ k) (u : ℝ) {x : ℝ} (hx : 0 < x) :
    |iteratedDeriv k (fun v => -(u / (2 * Real.pi)) * Real.log v) x|
      = |u| / (2 * Real.pi) * (Nat.factorial (k - 1) : ℝ) / x ^ k := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_log hk]
  have hpi := Real.pi_pos
  have hzp : x ^ (-1 - ((k - 1 : ℕ) : ℤ)) = 1 / x ^ k := by
    have : (-1 - ((k - 1 : ℕ) : ℤ)) = -(k : ℤ) := by omega
    rw [this, zpow_neg, zpow_natCast, one_div]
  rw [hzp, abs_mul, abs_mul, abs_mul, abs_neg, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial (k - 1) : ℝ)),
    abs_of_pos (by positivity : (0 : ℝ) < 1 / x ^ k)]
  ring

/-- **O teste da k-ésima derivada** aplicado a `Σ_{N<n≤2N} n^{−iu}`. -/
theorem gram_kth {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) {u : ℝ} (hu : 0 < u) :
    ‖gram (Ioc N (2 * N)) u‖ ≤
      57 * (2 : ℝ) ^ k * ((N : ℝ) * lamk k N u ^ (1 / (2 * (2 : ℝ) ^ (k - 1) - 2)) +
        (N : ℝ) ^ (1 - 2 / (2 : ℝ) ^ (k - 1)) *
          lamk k N u ^ (-(1 / (2 * (2 : ℝ) ^ (k - 1) - 2)))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  set f : ℝ → ℝ := fun v => -(u / (2 * Real.pi)) * Real.log v with hf
  have hlam : 0 < lamk k N u := by unfold lamk; positivity
  have hcd : ContDiffOn ℝ (k : ℕ∞) f (Set.Icc (N : ℝ) (2 * N)) := by
    refine contDiffOn_const.mul (Real.contDiffOn_log.mono ?_)
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    have : (N : ℝ) ≤ x := hx.1
    linarith
  have hbd : ∀ x ∈ Set.Icc (N : ℝ) (2 * N),
      lamk k N u ≤ |iteratedDeriv k f x| ∧ |iteratedDeriv k f x| ≤ (2 : ℝ) ^ k * lamk k N u := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hN0 hx.1
    rw [hf, abs_iteratedDeriv_fase (by omega) u hx0, abs_of_pos hu]
    unfold lamk
    have hxk1 : x ^ k ≤ (2 * (N : ℝ)) ^ k := pow_le_pow_left₀ hx0.le hx.2 k
    have hxk2 : (N : ℝ) ^ k ≤ x ^ k := pow_le_pow_left₀ hN0.le hx.1 k
    have hc : 0 ≤ u / (2 * Real.pi) * (Nat.factorial (k - 1) : ℝ) := by positivity
    constructor
    · exact div_le_div_of_nonneg_left hc (by positivity) hxk1
    · have e : (2 : ℝ) ^ k * (u / (2 * Real.pi) * (Nat.factorial (k - 1) : ℝ) / (2 * (N : ℝ)) ^ k)
          = u / (2 * Real.pi) * (Nat.factorial (k - 1) : ℝ) / (N : ℝ) ^ k := by
        rw [mul_pow]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_left hc (by positivity) hxk2
  have hab : (1 : ℝ) ≤ 2 * N - N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h := CircleMethod.norm_sum_Ioc_floor_stdExp_le_kth_deriv (k := k) (a := (N : ℝ))
    (b := 2 * (N : ℝ)) (f := f) (lam := lamk k N u) (h := (2 : ℝ) ^ k) hk hN0.le hab hlam
    (one_le_pow₀ (by norm_num)) hcd hbd
  have hfl1 : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
  have hfl2 : ⌊2 * (N : ℝ)⌋₊ = 2 * N := by
    rw [show (2 : ℝ) * N = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  rw [hfl1, hfl2, show 2 * (N : ℝ) - N = N by ring] at h
  rw [gram_eq_stdExp]
  have e : ∀ n : ℕ, faseZ u n = f n := by intro n; rw [hf, faseZ]; ring
  simp_rw [e]
  exact h

/-! ## 4. Ganho de potência -/

theorem dois_pot (k : ℕ) (hk : 2 ≤ k) : 2 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]; ring

/-- Expoente de ganho `2^{−(k+1)}`. -/
noncomputable def ganhoK (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (k + 1)

/-- **Ganho de potência** quando `N^{−3/2} ≤ lamk ≤ N^{−1/2}`. -/
theorem gram_potencia {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) {u : ℝ} (hu : 0 < u)
    (hlo : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ lamk k N u) (hhi : lamk k N u ≤ (N : ℝ) ^ (-(1 / 2 : ℝ))) :
    ‖gram (Ioc N (2 * N)) u‖ ≤ 114 * (2 : ℝ) ^ k * (N : ℝ) ^ (1 - ganhoK k) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h2k : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hd := dois_pot k hk
  have h2 : 2 / (2 : ℝ) ^ (k - 1) = 4 / (2 : ℝ) ^ k := by
    rw [← hd]; field_simp; ring
  set P : ℝ := (2 : ℝ) ^ k with hP
  set e : ℝ := 1 / (2 * (2 : ℝ) ^ (k - 1) - 2) with he
  have he' : e = 1 / (P - 2) := by rw [he, hd]
  have hP2 : 0 < P - 2 := by linarith
  have he0 : 0 < e := by rw [he']; positivity
  have hlam : 0 < lamk k N u := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hlo
  have hg : ganhoK k = 1 / (2 * P) := by
    rw [ganhoK, hP, pow_succ]; ring
  -- termo 1: N·lam^e ≤ N^{1 − e/2} ≤ N^{1 − g}
  have t1 : (N : ℝ) * lamk k N u ^ e ≤ (N : ℝ) ^ (1 - ganhoK k) := by
    have a1 : lamk k N u ^ e ≤ ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ e :=
      Real.rpow_le_rpow hlam.le hhi he0.le
    rw [← Real.rpow_mul hN0.le] at a1
    have a2 : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) * e) = (N : ℝ) ^ (1 - e / 2) := by
      rw [show (1 : ℝ) - e / 2 = 1 + (-(1 / 2 : ℝ) * e) by ring, Real.rpow_add hN0, Real.rpow_one]
    have a3 : (N : ℝ) ^ (1 - e / 2) ≤ (N : ℝ) ^ (1 - ganhoK k) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      rw [hg, he']
      have : 1 / (2 * P) ≤ 1 / (P - 2) / 2 := by
        rw [div_div, one_div_le_one_div (by positivity) (by positivity)]; linarith
      linarith
    calc (N : ℝ) * lamk k N u ^ e ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) * e) :=
          mul_le_mul_of_nonneg_left a1 hN0.le
      _ = (N : ℝ) ^ (1 - e / 2) := a2
      _ ≤ _ := a3
  -- termo 2: N^{1 − 4/P}·lam^{−e} ≤ N^{1 − 4/P + 3e/2} ≤ N^{1 − g}
  have t2 : (N : ℝ) ^ (1 - 2 / (2 : ℝ) ^ (k - 1)) * lamk k N u ^ (-e) ≤ (N : ℝ) ^ (1 - ganhoK k) := by
    have a1 : lamk k N u ^ (-e) ≤ ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ (-e) := by
      rw [Real.rpow_neg hlam.le, Real.rpow_neg (Real.rpow_nonneg hN0.le _)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hN0 _) _)
      exact Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) hlo he0.le
    rw [← Real.rpow_mul hN0.le] at a1
    have a2 : (N : ℝ) ^ (1 - 2 / (2 : ℝ) ^ (k - 1)) * (N : ℝ) ^ (-(3 / 2 : ℝ) * -e)
        = (N : ℝ) ^ (1 - 4 / P + 3 * e / 2) := by
      rw [← Real.rpow_add hN0, h2]; congr 1; ring
    have a3 : (N : ℝ) ^ (1 - 4 / P + 3 * e / 2) ≤ (N : ℝ) ^ (1 - ganhoK k) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      rw [hg, he']
      have key : 3 / (2 * (P - 2)) + 1 / (2 * P) ≤ 4 / P := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have e1 : 3 * (1 / (P - 2)) / 2 = 3 / (2 * (P - 2)) := by field_simp
      linarith
    calc (N : ℝ) ^ (1 - 2 / (2 : ℝ) ^ (k - 1)) * lamk k N u ^ (-e)
        ≤ (N : ℝ) ^ (1 - 2 / (2 : ℝ) ^ (k - 1)) * (N : ℝ) ^ (-(3 / 2 : ℝ) * -e) :=
          mul_le_mul_of_nonneg_left a1 (Real.rpow_nonneg hN0.le _)
      _ = _ := a2
      _ ≤ _ := a3
  have hmain := gram_kth hk hN hu
  rw [← he] at hmain
  calc ‖gram (Ioc N (2 * N)) u‖
      ≤ 57 * P * ((N : ℝ) * lamk k N u ^ e +
          (N : ℝ) ^ (1 - 2 / (2 : ℝ) ^ (k - 1)) * lamk k N u ^ (-e)) := hmain
    _ ≤ 57 * P * ((N : ℝ) ^ (1 - ganhoK k) + (N : ℝ) ^ (1 - ganhoK k)) := by
        gcongr
    _ = 114 * P * (N : ℝ) ^ (1 - ganhoK k) := by ring

/-! ## 5. Escolha de k -/

/-- Limite superior do k-ésimo teste. -/
noncomputable def supK (k N : ℕ) : ℝ :=
  2 * Real.pi * (2 * (N : ℝ)) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ)) / (Nat.factorial (k - 1) : ℝ)

theorem lamk_le_iff {k N : ℕ} (hN : 1 ≤ N) {u : ℝ} :
    lamk k N u ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) ↔ u ≤ supK k N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hf : (0 : ℝ) < (Nat.factorial (k - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2N : (0 : ℝ) < (2 * (N : ℝ)) ^ k := by positivity
  unfold lamk supK
  rw [div_le_iff₀ h2N, le_div_iff₀ hf]
  constructor
  · intro h
    have : u / (2 * Real.pi) * (Nat.factorial (k - 1) : ℝ) * (2 * Real.pi)
        ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * (N : ℝ)) ^ k * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    have e : u / (2 * Real.pi) * (Nat.factorial (k - 1) : ℝ) * (2 * Real.pi)
        = u * (Nat.factorial (k - 1) : ℝ) := by field_simp
    rw [e] at this; linarith
  · intro h
    have : u * (Nat.factorial (k - 1) : ℝ) / (2 * Real.pi)
        ≤ 2 * Real.pi * (2 * (N : ℝ)) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ)) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right h (by positivity)
    have e1 : u * (Nat.factorial (k - 1) : ℝ) / (2 * Real.pi)
        = u / (2 * Real.pi) * (Nat.factorial (k - 1) : ℝ) := by ring
    have e2 : 2 * Real.pi * (2 * (N : ℝ)) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ)) / (2 * Real.pi)
        = (N : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * (N : ℝ)) ^ k := by field_simp
    rw [e1, e2] at this; exact this

/-- `lamk (k+1) ≥ N^{−3/2}` quando `u > supK k` (k ≥ 2). -/
theorem lamk_succ_ge {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) {u : ℝ} (hu : supK k N < u) :
    (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ lamk (k + 1) N u := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hf : (0 : ℝ) < (Nat.factorial (k - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hfk : (Nat.factorial (k + 1 - 1) : ℝ) = k * (Nat.factorial (k - 1) : ℝ) := by
    rw [Nat.add_sub_cancel]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  -- lamk (k+1) = u k (k−1)! / (2π (2N)^{k+1}) > supK k · k (k−1)!/(2π(2N)^{k+1}) = k N^{−1/2}/(2N) ≥ N^{−3/2}
  have hsup : supK k N * (k * (Nat.factorial (k - 1) : ℝ)) / (2 * Real.pi) / (2 * (N : ℝ)) ^ (k + 1)
      = (k / 2) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) / N) := by
    unfold supK; rw [pow_succ]; field_simp
  have hN32 : (N : ℝ) ^ (-(3 / 2 : ℝ)) = (N : ℝ) ^ (-(1 / 2 : ℝ)) / N := by
    rw [show -(3 / 2 : ℝ) = -(1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hN0, Real.rpow_one]
  have hpos : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ)) / N := by positivity
  have hlt : supK k N * (k * (Nat.factorial (k - 1) : ℝ)) / (2 * Real.pi) / (2 * (N : ℝ)) ^ (k + 1)
      ≤ lamk (k + 1) N u := by
    unfold lamk
    rw [hfk]
    have h0 : 0 < k * (Nat.factorial (k - 1) : ℝ) := by positivity
    have : supK k N * (k * (Nat.factorial (k - 1) : ℝ)) ≤ u * (k * (Nat.factorial (k - 1) : ℝ)) :=
      mul_le_mul_of_nonneg_right hu.le h0.le
    have e : u / (2 * Real.pi) * (k * (Nat.factorial (k - 1) : ℝ)) / (2 * (N : ℝ)) ^ (k + 1)
        = u * (k * (Nat.factorial (k - 1) : ℝ)) / (2 * Real.pi) / (2 * (N : ℝ)) ^ (k + 1) := by ring
    rw [e]
    gcongr
  rw [hsup] at hlt
  rw [hN32]
  calc (N : ℝ) ^ (-(1 / 2 : ℝ)) / N ≤ (k / 2) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) / N) := by
        have : (1 : ℝ) ≤ k / 2 := by linarith
        nlinarith
    _ ≤ _ := hlt

/-- `lamk 2 ≥ N^{−3/2}` quando `u ≥ πN` e `N ≥ 64`. -/
theorem lamk_dois_ge {N : ℕ} (hN : 64 ≤ N) {u : ℝ} (hu : Real.pi * N ≤ u) :
    (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ lamk 2 N u := by
  have hN0 : (0 : ℝ) < N := by
    have : (64 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hpi := Real.pi_pos
  have h64 : (64 : ℝ) ≤ N := by exact_mod_cast hN
  -- lamk 2 = u/(2π)/(4N²) ≥ πN/(8πN²) = 1/(8N);  N^{−3/2} = 1/(N √N) ≤ 1/(8N) pois √N ≥ 8
  have hl : 1 / (8 * (N : ℝ)) ≤ lamk 2 N u := by
    unfold lamk
    simp only [Nat.factorial, Nat.succ_sub_one, Nat.factorial_one, Nat.cast_one, mul_one]
    rw [le_div_iff₀ (by positivity)]
    have : (1 : ℝ) / (8 * N) * (2 * N) ^ 2 = Real.pi * N / (2 * Real.pi) := by
      field_simp; ring
    rw [this]
    exact div_le_div_of_nonneg_right hu (by positivity)
  have hs : (8 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) hN0.le]; linarith
  have hN32 : (N : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((N : ℝ) * Real.sqrt N) := by
    rw [show -(3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hN0.le,
      Real.rpow_add hN0, Real.rpow_one, ← Real.sqrt_eq_rpow, inv_eq_one_div]
  rw [hN32]
  refine le_trans ?_ hl
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- **Escolha de k**: para `πN ≤ u ≤ supK K N` (N ≥ 64, K ≥ 2) há ganho de potência uniforme. -/
theorem gram_grande {K N : ℕ} (hK : 2 ≤ K) (hN : 64 ≤ N) {u : ℝ} (hu1 : Real.pi * N ≤ u)
    (hu2 : u ≤ supK K N) :
    ‖gram (Ioc N (2 * N)) u‖ ≤ 114 * (2 : ℝ) ^ K * (N : ℝ) ^ (1 - ganhoK K) := by
  have hN1 : 1 ≤ N := by omega
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu1
  classical
  have hex : ∃ k, 2 ≤ k ∧ u ≤ supK k N := ⟨K, hK, hu2⟩
  set k := Nat.find hex with hkdef
  have hks : 2 ≤ k ∧ u ≤ supK k N := Nat.find_spec hex
  have hkK : k ≤ K := Nat.find_min' hex ⟨hK, hu2⟩
  have hhi : lamk k N u ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := (lamk_le_iff hN1).mpr hks.2
  have hlo : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ lamk k N u := by
    by_cases hk2 : k = 2
    · rw [hk2]; exact lamk_dois_ge hN hu1
    · have hk3 : 3 ≤ k := by omega
      have hprev : ¬ (2 ≤ k - 1 ∧ u ≤ supK (k - 1) N) := Nat.find_min hex (by omega)
      have hlt : supK (k - 1) N < u := by
        by_contra h; push Not at h; exact hprev ⟨by omega, h⟩
      have := lamk_succ_ge (k := k - 1) (by omega) hN1 hlt
      rwa [Nat.sub_add_cancel (by omega)] at this
  have hb := gram_potencia hks.1 hN1 hu0 hlo hhi
  refine hb.trans ?_
  have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hkK
  have h2 : (N : ℝ) ^ (1 - ganhoK k) ≤ (N : ℝ) ^ (1 - ganhoK K) := by
    apply Real.rpow_le_rpow_of_exponent_le hN1r
    unfold ganhoK
    have : (1 : ℝ) / (2 : ℝ) ^ (K + 1) ≤ 1 / (2 : ℝ) ^ (k + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith
  have h3 : 0 ≤ (N : ℝ) ^ (1 - ganhoK k) := Real.rpow_nonneg (by linarith) _
  calc 114 * (2 : ℝ) ^ k * (N : ℝ) ^ (1 - ganhoK k)
      ≤ 114 * (2 : ℝ) ^ K * (N : ℝ) ^ (1 - ganhoK k) := by gcongr
    _ ≤ 114 * (2 : ℝ) ^ K * (N : ℝ) ^ (1 - ganhoK K) := by gcongr

end H1Lichtman

#print axioms H1Lichtman.gram_KL
#print axioms H1Lichtman.gram_kth
#print axioms H1Lichtman.gram_potencia
#print axioms H1Lichtman.gram_grande
