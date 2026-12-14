/-
# As hipóteses laterais da Prop. 9.1 com cotas explícitas   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Montagem assintótica: m, Ω, Sb, E e as
  contagens #Tup, #𝒜 da Prop. 9.1 (`prop91_h96`) em termos de S ≥ Σ_{i∈J} λ_i e P = e^{2S}.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `card_primeFactors_le_log` : ω(n) ≤ ln n / ln 2  (n ≥ 1).
  * `wP_le` : (λ_i ≥ 100, Λ ≤ λ_i) w_i(p) ≤ 3·e^{−Λ}.
  * `aProd_le_S` : a_g ≤ P.
  * `omega_le` : ω(a_f·a_g·n·n') ≤ (4S + 2·ln(2N))/ln 2.
  * `Sb_le` : prodTup t · a_g ≤ P^{k(nA+1)}·P.
  * `E_ok` : prodTup dt < 2^E com E = ⌈2S·k·nA/ln 2⌉ + 1.
  * `card_Tup_le` : #Tup(n) ≤ P^{k·n}.     * `card_Afam_le_S` : #𝒜 ≤ P^k.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * S = (ln x)^β: `aProd_le_exp` (H1Reducao); λ_i ≥ (ln x)^α ≥ 100 para x grande.
-/
import H13Num
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-- `ω(n) ≤ ln n / ln 2` (n ≥ 1). -/
theorem card_primeFactors_le_log {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ Real.log n / Real.log 2 := by
  have h2 : (2 : ℕ) ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h3 : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have h4 : ((2 : ℝ) ^ n.primeFactors.card) ≤ n := by exact_mod_cast h2.trans h3
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  have := Real.log_le_log (by positivity) h4
  rw [Real.log_pow] at this
  linarith

namespace DadosOp

variable {O : DadosOp}

/-- `w_i(p) ≤ 3·e^{−Λ}` (V_i ≥ 1/3, p > e^{λ_i} ≥ e^{Λ}). -/
theorem wP_le {i p : ℕ} (hl : 100 ≤ lam O.α O.x i) {Λ : ℝ} (hΛ : Λ ≤ lam O.α O.x i)
    (hp : p ∈ Pint O.α O.x i) : O.wP i p ≤ 3 * Real.exp (-Λ) := by
  have hv := Vi_ge hl
  have hv0 : 0 < O.Vi i := lt_of_lt_of_le (by norm_num) hv
  have hp1 : Real.exp Λ < p := lt_of_le_of_lt (Real.exp_le_exp.mpr hΛ) (mem_Pint.mp hp).2.1
  have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos _) hp1
  unfold wP
  rw [div_le_iff₀ (by positivity), Real.exp_neg]
  have h1 : 1 ≤ 3 * O.Vi i := by linarith
  have h2 : (Real.exp Λ)⁻¹ * p ≥ 1 := by
    rw [ge_iff_le, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]; linarith
  nlinarith [Real.exp_pos Λ, inv_pos.mpr (Real.exp_pos Λ)]

theorem aProd_le_S (hx : 1 ≤ O.x) {S : ℝ} (hS : ∑ i ∈ O.J, lam O.α O.x i ≤ S) {g : O.J → ℕ}
    (hg : g ∈ Afam O.α O.x O.J) : (aProd g : ℝ) ≤ Real.exp (2 * S) := by
  unfold aProd; push_cast
  exact prod_sub_S hx hS (subset_refl _) (fun i => mem_Afam.mp hg i)

/-- **Ω**: `ω(a_f a_g n n') ≤ (4S + 2·ln(2N))/ln 2`. -/
theorem omega_le (hx : 1 ≤ O.x) {S : ℝ} (hS : ∑ i ∈ O.J, lam O.α O.x i ≤ S) (hN : 0 < O.N)
    (hn : ∀ n ∈ Finset.Ioc O.u₂ O.v₂, O.N < n ∧ (n : ℝ) ≤ 2 * O.N)
    {f g : O.J → ℕ} (hf : f ∈ Afam O.α O.x O.J) (hg : g ∈ Afam O.α O.x O.J)
    {P P' : ℕ × ℕ} (hP : P ∈ O.caixa) (hP' : P' ∈ O.caixa) :
    ((aProd f * aProd g * P.2 * P'.2).primeFactors.card : ℝ) ≤
      (4 * S + 2 * Real.log (2 * O.N)) / Real.log 2 := by
  have hP2 := hn P.2 (Finset.mem_product.mp hP).2
  have hP2' := hn P'.2 (Finset.mem_product.mp hP').2
  have hf0 : 0 < aProd f := Finset.prod_pos fun i _ => (prime_of_mem_Pint (mem_Afam.mp hf i)).pos
  have hg0 : 0 < aProd g := Finset.prod_pos fun i _ => (prime_of_mem_Pint (mem_Afam.mp hg i)).pos
  have hq : (0 : ℝ) < P.2 := lt_trans hN hP2.1
  have hq' : (0 : ℝ) < P'.2 := lt_trans hN hP2'.1
  have hq1 : 1 ≤ P.2 := by exact_mod_cast (show (1 : ℝ) ≤ P.2 by
    have : (0 : ℕ) < P.2 := by exact_mod_cast hq
    exact_mod_cast this)
  have hq1' : 1 ≤ P'.2 := by
    have : (0 : ℕ) < P'.2 := by exact_mod_cast hq'
    omega
  have hn1 : 1 ≤ aProd f * aProd g * P.2 * P'.2 := by
    have := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hf0 hg0) (by omega : 0 < P.2)) (by omega : 0 < P'.2)
    omega
  refine (card_primeFactors_le_log hn1).trans ?_
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_le_div_of_nonneg_right _ hl2.le
  have ha := aProd_le_S hx hS hf
  have hb := aProd_le_S hx hS hg
  have hpos : (0 : ℝ) < ((aProd f * aProd g * P.2 * P'.2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < aProd f * aProd g * P.2 * P'.2 by omega)
  have hbound : ((aProd f * aProd g * P.2 * P'.2 : ℕ) : ℝ) ≤
      Real.exp (2 * S) * Real.exp (2 * S) * (2 * O.N) * (2 * O.N) := by
    push_cast
    have hf' : (0 : ℝ) ≤ aProd f := Nat.cast_nonneg _
    have hg' : (0 : ℝ) ≤ aProd g := Nat.cast_nonneg _
    gcongr
    · exact hP2.2
    · exact hP2'.2
  calc Real.log ((aProd f * aProd g * P.2 * P'.2 : ℕ) : ℝ)
      ≤ Real.log (Real.exp (2 * S) * Real.exp (2 * S) * (2 * O.N) * (2 * O.N)) :=
        Real.log_le_log hpos hbound
    _ = 4 * S + 2 * Real.log (2 * O.N) := by
        have h2N : (0 : ℝ) < 2 * O.N := by positivity
        rw [Real.log_mul (by positivity) h2N.ne', Real.log_mul (by positivity) h2N.ne',
          Real.log_mul (by positivity) (by positivity), Real.log_exp]
        ring

/-- **Sb**: `prodTup t·a_g ≤ P^{k(nA+1)}·P`, P = e^{2S}. -/
theorem Sb_le (hx : 1 ≤ O.x) {S : ℝ} (hS : ∑ i ∈ O.J, lam O.α O.x i ≤ S)
    {t : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1)) {g : O.J → ℕ}
    (hg : g ∈ Afam O.α O.x O.J) :
    (prodTup t : ℝ) * aProd g ≤ Real.exp (2 * S) ^ (O.J.card * (O.nA + 1)) * Real.exp (2 * S) := by
  have h1 : (prodTup t : ℝ) ≤ Real.exp (2 * S) ^ (O.J.card * (O.nA + 1)) :=
    prodTup_le ht (fun i hi p hp => p_le_S hx hS hi hp)
  exact mul_le_mul h1 (aProd_le_S hx hS hg) (Nat.cast_nonneg _) (by positivity)

/-- **E**: com `E = ⌈2S·k·nA/ln 2⌉ + 1`, `prodTup dt < 2^E`. -/
theorem E_ok (hx : 1 ≤ O.x) {S : ℝ} (hS : ∑ i ∈ O.J, lam O.α O.x i ≤ S)
    {dt : O.J → Fin O.nA → ℕ} (hdt : dt ∈ O.Tup O.nA) :
    prodTup dt < 2 ^ (⌈2 * S * (O.J.card * O.nA) / Real.log 2⌉₊ + 1) := by
  have h1 : (prodTup dt : ℝ) ≤ Real.exp (2 * S) ^ (O.J.card * O.nA) :=
    prodTup_le hdt (fun i hi p hp => p_le_S hx hS hi hp)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set E := ⌈2 * S * (O.J.card * O.nA) / Real.log 2⌉₊ + 1
  have hE : 2 * S * (O.J.card * O.nA) < E * Real.log 2 := by
    have h := Nat.le_ceil (2 * S * (O.J.card * O.nA) / Real.log 2)
    rw [div_le_iff₀ hl2] at h
    have : ((E : ℕ) : ℝ) = (⌈2 * S * (O.J.card * O.nA) / Real.log 2⌉₊ : ℝ) + 1 := by
      simp [E]
    rw [this]; nlinarith
  have h2 : Real.exp (2 * S) ^ (O.J.card * O.nA) < (2 : ℝ) ^ E := by
    rw [← Real.exp_nat_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_lt_exp.mpr
    push_cast
    linarith
  exact_mod_cast lt_of_le_of_lt h1 h2

/-- `#Tup n ≤ P^{k·n}`. -/
theorem card_Tup_le (hx : 1 ≤ O.x) {S : ℝ} (hS : ∑ i ∈ O.J, lam O.α O.x i ≤ S) (n : ℕ) :
    ((O.Tup n).card : ℝ) ≤ Real.exp (2 * S) ^ (O.J.card * n) := by
  unfold Tup
  rw [Fintype.card_piFinset]
  push_cast
  have h : ∀ i : O.J, ((tupInj (Pint O.α O.x i) n).card : ℝ) ≤ Real.exp (2 * S) ^ n := by
    intro i
    have h1 : (tupInj (Pint O.α O.x i) n).card ≤ (Pint O.α O.x i).card ^ n := by
      unfold tupInj
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : ((Pint O.α O.x i).card : ℝ) ≤ Real.exp (2 * S) :=
      (card_Pint_le _ _ _).trans (Real.exp_le_exp.mpr (by linarith [lam_le_S hx hS i.2]))
    calc ((tupInj (Pint O.α O.x i) n).card : ℝ) ≤ ((Pint O.α O.x i).card : ℝ) ^ n := by
          exact_mod_cast h1
      _ ≤ Real.exp (2 * S) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 n
  calc ∏ i : O.J, ((tupInj (Pint O.α O.x i) n).card : ℝ) ≤ ∏ _i : O.J, Real.exp (2 * S) ^ n :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => h i)
    _ = Real.exp (2 * S) ^ (O.J.card * n) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul, Nat.mul_comm]

/-- `#𝒜 ≤ P^k`. -/
theorem card_Afam_le_S (hx : 1 ≤ O.x) {S : ℝ} (hS : ∑ i ∈ O.J, lam O.α O.x i ≤ S) :
    ((Afam O.α O.x O.J).card : ℝ) ≤ Real.exp (2 * S) ^ O.J.card := by
  unfold Afam
  rw [Fintype.card_piFinset]
  push_cast
  calc ∏ i : O.J, ((Pint O.α O.x i).card : ℝ) ≤ ∏ _i : O.J, Real.exp (2 * S) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
          (fun i _ => (card_Pint_le _ _ _).trans (Real.exp_le_exp.mpr (by linarith [lam_le_S hx hS i.2])))
    _ = Real.exp (2 * S) ^ O.J.card := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.card_primeFactors_le_log
#print axioms H1Lichtman.DadosOp.wP_le
#print axioms H1Lichtman.DadosOp.omega_le
#print axioms H1Lichtman.DadosOp.Sb_le
#print axioms H1Lichtman.DadosOp.E_ok
#print axioms H1Lichtman.DadosOp.card_Tup_le
#print axioms H1Lichtman.DadosOp.card_Afam_le_S
