/-
# A soma de uma aresta relativa nos determinantes   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Item (e) da etapa 1.3, bloco 2: o fator Σ_n ‖K(t, t', l, −n)‖ de
  `h96_uniforme` limitado pelo peso da aresta de tuplas vezes H_s.

DEFINIÇÕES
  * `kerA D t t' l = [compat ∧ D ≤ d_l < 2D]·|pesoT|/(nA+1)^k` : o peso da aresta de tuplas.
  * `HsC = 1 + #[−⌈9Y⌉, ⌈9Y⌉]·16·L^{3A₀}/Y`.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `soma_multiplos` : d > 0, f ≥ 0 só não nula em Ks ⟹ Σ_{n ∈ S} [d ∣ −n]·f((−n)/d) ≤ Σ_{k ∈ Ks} f(k).
  * `kerA_nonneg`.
  * `soma_n_KwTZ` : (L ≥ 1, A₀ > 0, Y > 0, D > 0) Σ_{|n| ≤ M} ‖K(t, t', l, −n)‖ ≤ kerA·HsC.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * O suporte de H^min (|k| < 9Y, `abs_lt_de_Hmin`) e `soma_Hmin_le` (arquivos H13 anteriores).
-/
import H13H96Uniforme
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-- Soma sobre os múltiplos de `d`: `Σ_{n ∈ S} [d ∣ −n]·f((−n)/d) ≤ Σ_{k ∈ Ks} f(k)` quando `f ≥ 0`
e `f` só é não nula em `Ks`. -/
theorem soma_multiplos {d : ℤ} (hd : 0 < d) (S Ks : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hK : ∀ k, f k ≠ 0 → k ∈ Ks) :
    ∑ n ∈ S, (if d ∣ -n then f ((-n) / d) else 0) ≤ ∑ k ∈ Ks, f k := by
  classical
  set S' := S.filter (fun n => d ∣ -n ∧ f ((-n) / d) ≠ 0)
  have e1 : ∑ n ∈ S, (if d ∣ -n then f ((-n) / d) else 0) = ∑ n ∈ S', f ((-n) / d) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases h1 : d ∣ -n
    · by_cases h2 : f ((-n) / d) = 0
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  rw [e1]
  refine Finset.sum_le_sum_of_injOn (fun n => (-n) / d) ?_ ?_ (fun n _ => le_rfl)
    (fun k _ _ => hf k)
  · intro n hn n' hn' he
    have h1 := (Finset.mem_filter.mp hn).2.1
    have h2 := (Finset.mem_filter.mp hn').2.1
    simp only at he
    have : -n = -n' := by
      rw [← Int.ediv_mul_cancel h1, ← Int.ediv_mul_cancel h2, he]
    linarith
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    exact hK _ (Finset.mem_filter.mp hn).2.2

section defsKer
variable (O)

open Classical in
/-- **O peso de uma aresta de tuplas** (sem o determinante): `[compat ∧ D ≤ d_l < 2D]·|pesoT|/(nA+1)^k`. -/
noncomputable def kerA (Dd : ℝ) (t t' : O.J → Fin (O.nA + 1) → ℕ) (l : O.J → Fin (O.nA + 1)) : ℝ :=
  if compat l t t' ∧ Dd ≤ (prodTup (dPos t l) : ℝ) ∧ (prodTup (dPos t l) : ℝ) < 2 * Dd then
    1 / ((O.nA + 1 : ℝ) ^ O.J.card) * |O.pesoT Dd l ((0, 0), t) ((0, 0), t')|
  else 0

/-- A constante `H_s = 1 + #[−⌈9Y⌉, ⌈9Y⌉]·16·L^{3A₀}/Y`. -/
noncomputable def HsC : ℝ :=
  1 + ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y)

end defsKer

theorem kerA_nonneg (Dd : ℝ) (t t' : O.J → Fin (O.nA + 1) → ℕ) (l : O.J → Fin (O.nA + 1)) :
    0 ≤ O.kerA Dd t t' l := by
  classical
  unfold kerA
  split_ifs
  · positivity
  · exact le_rfl

/-- **A soma de uma aresta nos determinantes**: `Σ_{|n| ≤ M} ‖K(t, t', l, −n)‖ ≤ kerA·H_s`. -/
theorem soma_n_KwTZ (hL : 1 ≤ O.L) (hA0 : 0 < O.A₀) (hY : 0 < O.Y) {Dd : ℝ} (hD : 0 < Dd)
    (t t' : O.J → Fin (O.nA + 1) → ℕ) (l : O.J → Fin (O.nA + 1)) (M : ℤ) :
    ∑ n ∈ Finset.Icc (-M) M, ‖O.KwTZ Dd t t' l (-n)‖ ≤ O.kerA Dd t t' l * O.HsC := by
  classical
  by_cases hc : compat l t t' ∧ Dd ≤ (prodTup (dPos t l) : ℝ) ∧ (prodTup (dPos t l) : ℝ) < 2 * Dd
  · have hkA : O.kerA Dd t t' l =
        1 / ((O.nA + 1 : ℝ) ^ O.J.card) * |O.pesoT Dd l ((0, 0), t) ((0, 0), t')| := by
      unfold kerA; rw [if_pos hc]
    set d := prodTup (dPos t l) with hd
    have hdpos : (0 : ℤ) < (d : ℤ) := by
      have : (0 : ℝ) < (d : ℝ) := by linarith [hc.2.1]
      exact_mod_cast this
    have e1 : ∀ n : ℤ, ‖O.KwTZ Dd t t' l (-n)‖ =
        O.kerA Dd t t' l * (if (d : ℤ) ∣ -n then
          ‖Hmin O.L O.A₀ O.Y ((-n) / (d : ℤ)) (aProd (bPos t' l)) (aProd (bPos t l))‖ else 0) := by
      intro n
      unfold KwTZ
      by_cases hdv : (d : ℤ) ∣ -n
      · rw [if_pos ⟨hc.1, hc.2.1, hc.2.2, hdv⟩, if_pos hdv, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, hkA, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((O.nA + 1 : ℝ) ^ O.J.card))]
      · rw [if_neg (fun h => hdv h.2.2.2), if_neg hdv, norm_zero, mul_zero]
    rw [Finset.sum_congr rfl (fun n _ => e1 n), ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (kerA_nonneg Dd t t' l)
    refine le_trans (soma_multiplos hdpos (Finset.Icc (-M) M) (Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉)
      (fun k => ‖Hmin O.L O.A₀ O.Y k (aProd (bPos t' l)) (aProd (bPos t l))‖)
      (fun _ => norm_nonneg _) ?_) ?_
    · intro k hk
      have hne : Hmin O.L O.A₀ O.Y k (aProd (bPos t' l)) (aProd (bPos t l)) ≠ 0 :=
        fun h0 => hk (by rw [h0, norm_zero])
      have hab := abs_lt_de_Hmin hY hne
      rw [abs_lt] at hab
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have h1 : (-(⌈9 * O.Y⌉ : ℝ)) ≤ (k : ℝ) := by linarith [Int.le_ceil (9 * O.Y)]
        exact_mod_cast h1
      · have h1 : (k : ℝ) ≤ (⌈9 * O.Y⌉ : ℝ) := by linarith [Int.le_ceil (9 * O.Y)]
        exact_mod_cast h1
    · unfold HsC
      exact soma_Hmin_le hL hA0 hY _ _ _
  · have hkA : O.kerA Dd t t' l = 0 := by unfold kerA; rw [if_neg hc]
    have e0 : ∀ n : ℤ, ‖O.KwTZ Dd t t' l (-n)‖ = 0 := by
      intro n
      unfold KwTZ
      rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩), norm_zero]
    rw [Finset.sum_congr rfl (fun n _ => e0 n), Finset.sum_const_zero, hkA, zero_mul]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.soma_multiplos
#print axioms H1Lichtman.DadosOp.soma_n_KwTZ
