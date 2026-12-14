/-
# A decomposição do bloco (A, 2A] do vazamento   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

DEFINIÇÕES
  tipT α x B k N = Σ_{H típico} ψ_H(N)      (a parte típica dos padrões).

O QUE ESTÁ PROVADO (sem hipótese além das escritas)
  * `tipT_add_excep` : tipT + excep = 1.
  * `Lam_sub_LamZ_le`: |Λ(n) − Λ_z(n)| ≤ np(n) se n > z.
  * `vaughan_bloco`  : para n > W, Λ_z(n) = (a * log R_z)(n) − (a * Λ_≤ * R_z)(n) + (b * Bc)(n).
  * `bloco_decomp`   : a soma do vazamento no bloco (A, 2A] é
        Σ Λ·g·excep + Σ (Λ − Λ_z)·g·tipT
        + Σ_{H típico} [ Σ (a * log R_z)·g·ψ_H − Σ (a * Λ_≤ * R_z)·g·ψ_H + Σ (b * Bc)·g·ψ_H ].
  * `cota_np`        : |Σ (Λ − Λ_z)·g·tipT| ≤ Hm·⌊Y⌋·2√(2A)·ln(2A).
-/
import VazamentoBloco
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- A parte típica dos padrões. -/
noncomputable def tipT (α x : ℝ) (B k : ℕ) (N : ℕ) : ℝ :=
  ∑ H ∈ (Finset.Icc 1 B).powerset with tipico k H, padrao α x B H N

theorem tipT_add_excep (α x : ℝ) (B k N : ℕ) : tipT α x B k N + excep α x B k N = 1 := by
  unfold tipT excep
  rw [Finset.sum_filter_add_sum_filter_not]
  exact soma_padroes B N

theorem tipT_nonneg (α x : ℝ) (B k N : ℕ) : 0 ≤ tipT α x B k N :=
  Finset.sum_nonneg fun H _ => padrao_nonneg B H N

theorem tipT_le_one (α x : ℝ) (B k N : ℕ) : tipT α x B k N ≤ 1 := by
  have h1 := tipT_add_excep α x B k N
  have h2 := excep_nonneg α x B k N
  linarith

theorem Lam_sub_LamZ_le {z : ℝ} {n : ℕ} (hn : z < n) : |Λ n - LamZ z n| ≤ np n := by
  rw [LamZ_apply]
  by_cases hp : n.Prime
  · have hR : Rz z n = 1 := by
      rw [Rz_apply]
      refine ite_eq_left ⟨hp.ne_zero, fun p hpn => ?_⟩
      rw [hp.primeFactors, Finset.mem_singleton] at hpn
      rw [hpn]; exact hn
    rw [hR, mul_one, sub_self, abs_zero]
    exact np_nonneg n
  · have hnp : np n = Λ n := by unfold np; rw [ite_eq_right hp]
    rw [hnp]
    have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    have h0 := Rz_nonneg z n
    have h1 := Rz_le_one z n
    rw [abs_le]
    constructor <;> nlinarith

theorem vaughan_bloco (z W : ℝ) {n : ℕ} (hn : W < n) :
    LamZ z n = (aV z W * LogZ z) n - (aV z W * LamLe z W * Rz z) n + (bV z W * Bc z W) n := by
  have h := congrArg (fun F : ArithmeticFunction ℝ => F n) (vaughan z W)
  simp only [ArithmeticFunction.add_apply, sub_eq_add_neg, ArithmeticFunction.neg_apply] at h
  have hLe : LamLe z W n = 0 := by
    show (if (n : ℝ) ≤ W then LamZ z n else 0) = 0
    rw [ite_eq_right (not_le.mpr hn)]
  rw [h, hLe, Bc, ← mul_assoc]
  ring

/-- **A decomposição do bloco.** -/
theorem bloco_decomp (α x : ℝ) (B k : ℕ) (z W : ℝ) (g : ℕ → ℝ) {A : ℕ} (hW : W ≤ A) :
    ∑ n ∈ Finset.Ioc A (2 * A), Λ n * g (n + 2)
      = ∑ n ∈ Finset.Ioc A (2 * A), Λ n * g (n + 2) * excep α x B k (n + 2)
        + ∑ n ∈ Finset.Ioc A (2 * A), (Λ n - LamZ z n) * g (n + 2) * tipT α x B k (n + 2)
        + ∑ H ∈ (Finset.Icc 1 B).powerset with tipico k H,
            (∑ n ∈ Finset.Ioc A (2 * A), (aV z W * LogZ z) n * (g (n + 2) * padrao α x B H (n + 2))
              - ∑ n ∈ Finset.Ioc A (2 * A),
                  (aV z W * LamLe z W * Rz z) n * (g (n + 2) * padrao α x B H (n + 2))
              + ∑ n ∈ Finset.Ioc A (2 * A),
                  (bV z W * Bc z W) n * (g (n + 2) * padrao α x B H (n + 2))) := by
  have hterm : ∀ n ∈ Finset.Ioc A (2 * A), Λ n * g (n + 2)
      = Λ n * g (n + 2) * excep α x B k (n + 2)
        + (Λ n - LamZ z n) * g (n + 2) * tipT α x B k (n + 2)
        + ∑ H ∈ (Finset.Icc 1 B).powerset with tipico k H,
            ((aV z W * LogZ z) n * (g (n + 2) * padrao α x B H (n + 2))
              - (aV z W * LamLe z W * Rz z) n * (g (n + 2) * padrao α x B H (n + 2))
              + (bV z W * Bc z W) n * (g (n + 2) * padrao α x B H (n + 2))) := by
    intro n hn
    have hnW : W < (n : ℝ) := by
      have : A < n := (Finset.mem_Ioc.mp hn).1
      have : (A : ℝ) < n := by exact_mod_cast this
      linarith
    have hV := vaughan_bloco z W hnW
    have e1 : ∑ H ∈ (Finset.Icc 1 B).powerset with tipico k H,
          ((aV z W * LogZ z) n * (g (n + 2) * padrao α x B H (n + 2))
            - (aV z W * LamLe z W * Rz z) n * (g (n + 2) * padrao α x B H (n + 2))
            + (bV z W * Bc z W) n * (g (n + 2) * padrao α x B H (n + 2)))
        = LamZ z n * g (n + 2) * tipT α x B k (n + 2) := by
      unfold tipT
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun H _ => ?_
      rw [hV]; ring
    rw [e1]
    have e2 := tipT_add_excep α x B k (n + 2)
    have e3 : excep α x B k (n + 2) = 1 - tipT α x B k (n + 2) := by linarith
    rw [e3]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

/-- O resto `Λ − Λ_z` no bloco. -/
theorem cota_np (α x : ℝ) (B k : ℕ) {z : ℝ} {h : ℕ → ℝ} {Y Hm : ℝ}
    (hY : ∀ k : ℕ, Y ≤ k → h k = 0) (hH : ∀ k, |h k| ≤ Hm) {A : ℕ} (hA : 1 ≤ A) (hz : z ≤ A) :
    |∑ n ∈ Finset.Ioc A (2 * A), (Λ n - LamZ z n) * gV h (n + 2) * tipT α x B k (n + 2)|
      ≤ Hm * ⌊Y⌋₊ * (2 * Real.sqrt (2 * A) * Real.log (2 * A)) := by
  have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have hg : ∀ v, |gV h v| ≤ Hm * ⌊Y⌋₊ := by
    intro v
    have h1 := abs_gV_le hY hH v
    have h2 := tauY_le Y v
    have h3 : ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (if k ∣ v then (1 : ℝ) else 0) ≤ ⌊Y⌋₊ := by
      calc ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (if k ∣ v then (1 : ℝ) else 0)
          ≤ ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = ⌊Y⌋₊ := by simp
    have : tauY Y v ≤ ⌊Y⌋₊ := h2.trans h3
    calc |gV h v| ≤ Hm * ((v.divisors.filter (fun k : ℕ => (k : ℝ) < Y)).card : ℝ) := h1
      _ = Hm * tauY Y v := rfl
      _ ≤ Hm * ⌊Y⌋₊ := mul_le_mul_of_nonneg_left this hHm
  have hterm : ∀ n ∈ Finset.Ioc A (2 * A),
      |(Λ n - LamZ z n) * gV h (n + 2) * tipT α x B k (n + 2)| ≤ Hm * ⌊Y⌋₊ * np n := by
    intro n hn
    have hzn : z < n := by
      have : A < n := (Finset.mem_Ioc.mp hn).1
      have : (A : ℝ) < n := by exact_mod_cast this
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg (tipT_nonneg α x B k _)]
    have h1 := Lam_sub_LamZ_le hzn
    have h2 := hg (n + 2)
    have h3 := tipT_le_one α x B k (n + 2)
    have h4 := tipT_nonneg α x B k (n + 2)
    calc |Λ n - LamZ z n| * |gV h (n + 2)| * tipT α x B k (n + 2)
        ≤ np n * (Hm * ⌊Y⌋₊) * 1 := by
          apply mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (np_nonneg n)) h3 h4
          exact mul_nonneg (np_nonneg n) (by positivity)
      _ = Hm * ⌊Y⌋₊ * np n := by ring
  have hsum : ∑ n ∈ Finset.Ioc A (2 * A), np n ≤ 2 * Real.sqrt (2 * A) * Real.log (2 * A) := by
    calc ∑ n ∈ Finset.Ioc A (2 * A), np n ≤ ∑ n ∈ Finset.Icc 1 (2 * A), np n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            have := Finset.mem_Ioc.mp hn
            exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
          · intro n _ _; exact np_nonneg n
      _ ≤ 2 * Real.sqrt ((2 * A : ℕ) : ℝ) * Real.log ((2 * A : ℕ) : ℝ) := soma_np_le _ (by omega)
      _ = 2 * Real.sqrt (2 * A) * Real.log (2 * A) := by push_cast; ring
  calc _ ≤ ∑ n ∈ Finset.Ioc A (2 * A), |(Λ n - LamZ z n) * gV h (n + 2) * tipT α x B k (n + 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Ioc A (2 * A), Hm * ⌊Y⌋₊ * np n := Finset.sum_le_sum hterm
    _ = Hm * ⌊Y⌋₊ * ∑ n ∈ Finset.Ioc A (2 * A), np n := by rw [Finset.mul_sum]
    _ ≤ Hm * ⌊Y⌋₊ * (2 * Real.sqrt (2 * A) * Real.log (2 * A)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

end CotaDoVazamento

#print axioms CotaDoVazamento.bloco_decomp
#print axioms CotaDoVazamento.cota_np
