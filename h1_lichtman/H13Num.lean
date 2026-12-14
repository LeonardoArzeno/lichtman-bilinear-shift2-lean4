/-
# A cota uniforme Nb (número de intervalos de r ruins)   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Montagem assintótica: a hipótese hNb da
  Prop. 9.1 (num1 t + num2 t ≤ Nb) com Nb explícito.

DEFINIÇÕES
  * nenhuma nova (num1, numPar, num2 em H13Conta; nPar, prodsZ, escT, pesoTf em H13BomEstado).

O QUE ESTÁ PROVADO (x ≥ 1, Σ_{i∈J} λ_i ≤ S, P = e^{2S}, t família de tuplas)
  * `lam_le_S`, `p_le_S` : λ_i ≤ S e todo primo de P_i é ≤ P.
  * `prod_sub_S`, `Z_le_S`, `tf_le_S` : produtos de primos de intervalos distintos são ≤ P.
  * `num1_le` : num1 t ≤ (nA+1)^k·Y^{1/5}·(Y^{1/5}·P^{k·nA} + 1).
  * `numPar_le` : numPar ≤ (nA+1)^{2k}·#Z²·(2·P^{k·nA}·P·P + 1).
  * `num2_le` : (V_i > 0, J com folga ≥ 3 e índices ≥ 1)
        num2 t ≤ 2^k·e^{S/4}·(nA+1)^{2k}·P²·(2·P^{k·nA}·P·P + 1).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * S = (ln x)^β: `aProd_le_exp` (H1Reducao) dá Σ_{i∈J} λ_i ≤ (ln x)^β para J ⊆ [1, nB].
-/
import H13TermoR
import H13Teste917
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

theorem lam_le_S (hx : 1 ≤ O.x) {S : ℝ} (hS : ∑ i ∈ O.J, lam O.α O.x i ≤ S) {i : ℕ} (hi : i ∈ O.J) :
    lam O.α O.x i ≤ S := by
  have h0 : ∀ j ∈ O.J, 0 ≤ lam O.α O.x j := fun j _ => by
    unfold lam; have := Real.rpow_nonneg (Real.log_nonneg hx) O.α; positivity
  exact (Finset.single_le_sum h0 hi).trans hS

theorem p_le_S (hx : 1 ≤ O.x) {S : ℝ} (hS : ∑ i ∈ O.J, lam O.α O.x i ≤ S) {i : ℕ} (hi : i ∈ O.J)
    {p : ℕ} (hp : p ∈ Pint O.α O.x i) : (p : ℝ) ≤ Real.exp (2 * S) :=
  (mem_Pint.mp hp).2.2.trans (Real.exp_le_exp.mpr (by linarith [lam_le_S hx hS hi]))

/-- Um produto de primos de intervalos distintos de um subconjunto de J é ≤ e^{2S}. -/
theorem prod_sub_S (hx : 1 ≤ O.x) {S : ℝ} (hS : ∑ i ∈ O.J, lam O.α O.x i ≤ S) {T : Finset ℕ}
    (hT : T ⊆ O.J) {z : T → ℕ} (hz : ∀ i : T, z i ∈ Pint O.α O.x i) :
    (∏ i : T, (z i : ℝ)) ≤ Real.exp (2 * S) := by
  have h0 : ∀ j ∈ O.J, 0 ≤ lam O.α O.x j := fun j _ => by
    unfold lam; have := Real.rpow_nonneg (Real.log_nonneg hx) O.α; positivity
  calc (∏ i : T, (z i : ℝ)) ≤ ∏ i : T, Real.exp (2 * lam O.α O.x i) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (mem_Pint.mp (hz i)).2.2)
    _ = Real.exp (2 * ∑ i ∈ T, lam O.α O.x i) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_coe_sort T (fun i => 2 * lam O.α O.x i)
    _ ≤ Real.exp (2 * S) := by
        apply Real.exp_le_exp.mpr
        have : ∑ i ∈ T, lam O.α O.x i ≤ ∑ i ∈ O.J, lam O.α O.x i :=
          Finset.sum_le_sum_of_subset_of_nonneg hT (fun j hj _ => h0 j hj)
        linarith

theorem Z_le_S (hx : 1 ≤ O.x) {S : ℝ} (hS : ∑ i ∈ O.J, lam O.α O.x i ≤ S) {I : Finset ℕ}
    (hIJ : I ⊆ O.J) {Z : ℕ} (hZ : Z ∈ O.prodsZ I (I.sup id)) : (Z : ℝ) ≤ Real.exp (2 * S) := by
  unfold prodsZ at hZ
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hZ
  push_cast
  exact prod_sub_S hx hS ((Finset.erase_subset _ _).trans hIJ) (fun i => Fintype.mem_piFinset.mp hz i)

theorem tf_le_S (hx : 1 ≤ O.x) {S : ℝ} (hS : ∑ i ∈ O.J, lam O.α O.x i ≤ S) {I : Finset ℕ}
    {tf : (O.J \ I : Finset ℕ) → ℕ} (htf : tf ∈ O.escT I) :
    ((∏ i : (O.J \ I : Finset ℕ), tf i : ℕ) : ℝ) ≤ Real.exp (2 * S) := by
  push_cast
  exact prod_sub_S hx hS Finset.sdiff_subset (fun i => Fintype.mem_piFinset.mp htf i)

/-- **num1**: `num1 t ≤ (nA+1)^k·Y^{1/5}·(Y^{1/5}·P^{k·nA} + 1)`, P = e^{2S}. -/
theorem num1_le (hx : 1 ≤ O.x) {S : ℝ} (hS : ∑ i ∈ O.J, lam O.α O.x i ≤ S) (hY : 0 < O.Y)
    {t : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1)) :
    O.num1 t ≤ ((O.nA + 1 : ℕ) : ℝ) ^ O.J.card * (O.Y ^ (1 / 5 : ℝ) *
      (O.Y ^ (1 / 5 : ℝ) * Real.exp (2 * S) ^ (O.J.card * O.nA) + 1)) := by
  have hY5 : 0 ≤ O.Y ^ (1 / 5 : ℝ) := Real.rpow_nonneg hY.le _
  unfold num1
  have hterm : ∀ l : O.J → Fin (O.nA + 1), ∑ m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊,
      (((m * prodTup (dPos t l) : ℕ) : ℝ) + 1)
        ≤ O.Y ^ (1 / 5 : ℝ) * (O.Y ^ (1 / 5 : ℝ) * Real.exp (2 * S) ^ (O.J.card * O.nA) + 1) := by
    intro l
    have hd : (prodTup (dPos t l) : ℝ) ≤ Real.exp (2 * S) ^ (O.J.card * O.nA) :=
      prodTup_le (dPos_mem_Tup ht l) (fun i hi p hp => p_le_S hx hS hi hp)
    calc ∑ m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊, (((m * prodTup (dPos t l) : ℕ) : ℝ) + 1)
        ≤ ∑ _m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊,
            (O.Y ^ (1 / 5 : ℝ) * Real.exp (2 * S) ^ (O.J.card * O.nA) + 1) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm2 : (m : ℝ) ≤ O.Y ^ (1 / 5 : ℝ) := by
            have := (Finset.mem_Icc.mp hm).2
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le hY5)
          push_cast
          have : (m : ℝ) * prodTup (dPos t l) ≤ O.Y ^ (1 / 5 : ℝ) * Real.exp (2 * S) ^ (O.J.card * O.nA) :=
            mul_le_mul hm2 hd (Nat.cast_nonneg _) hY5
          linarith
      _ = (⌊O.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * (O.Y ^ (1 / 5 : ℝ) * Real.exp (2 * S) ^ (O.J.card * O.nA) + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ O.Y ^ (1 / 5 : ℝ) * (O.Y ^ (1 / 5 : ℝ) * Real.exp (2 * S) ^ (O.J.card * O.nA) + 1) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hY5) (by positivity)
  calc ∑ l : O.J → Fin (O.nA + 1), ∑ m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊,
        (((m * prodTup (dPos t l) : ℕ) : ℝ) + 1)
      ≤ ∑ _l : O.J → Fin (O.nA + 1),
          O.Y ^ (1 / 5 : ℝ) * (O.Y ^ (1 / 5 : ℝ) * Real.exp (2 * S) ^ (O.J.card * O.nA) + 1) :=
        Finset.sum_le_sum fun l _ => hterm l
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        ring

/-- **numPar**: `numPar ≤ (nA+1)^{2k}·#Z²·(2·P^{k·nA}·P·P + 1)`. -/
theorem numPar_le (hx : 1 ≤ O.x) {S : ℝ} (hS : ∑ i ∈ O.J, lam O.α O.x i ≤ S) {I : Finset ℕ}
    (hIJ : I ⊆ O.J) {t : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1))
    {tf : (O.J \ I : Finset ℕ) → ℕ} (htf : tf ∈ O.escT I) :
    O.numPar I t tf ≤ ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) *
      ((O.prodsZ I (I.sup id)).card : ℝ) ^ 2 *
        (2 * (Real.exp (2 * S) ^ (O.J.card * O.nA) * Real.exp (2 * S)) * Real.exp (2 * S) + 1) := by
  set P := Real.exp (2 * S) with hP
  have hP0 : 0 ≤ P := (Real.exp_pos _).le
  have hT := tf_le_S hx hS htf
  have hterm : ∀ (l l' : O.J → Fin (O.nA + 1)) (Z Z' : ℕ), Z ∈ O.prodsZ I (I.sup id) →
      Z' ∈ O.prodsZ I (I.sup id) →
      (if prodTup (dPos t l) * Z ≠ prodTup (dPos t l') * Z' then
        ((O.nPar t l l' Z Z' (∏ i : (O.J \ I : Finset ℕ), tf i) : ℕ) : ℝ) + 1 else 0)
        ≤ 2 * (P ^ (O.J.card * O.nA) * P) * P + 1 := by
    intro l l' Z Z' hZ hZ'
    have hd : (prodTup (dPos t l) : ℝ) ≤ P ^ (O.J.card * O.nA) :=
      prodTup_le (dPos_mem_Tup ht l) (fun i hi p hp => p_le_S hx hS hi hp)
    have hd' : (prodTup (dPos t l') : ℝ) ≤ P ^ (O.J.card * O.nA) :=
      prodTup_le (dPos_mem_Tup ht l') (fun i hi p hp => p_le_S hx hS hi hp)
    have hz := Z_le_S hx hS hIJ hZ
    have hz' := Z_le_S hx hS hIJ hZ'
    have hPn : 0 ≤ P ^ (O.J.card * O.nA) := pow_nonneg hP0 _
    split_ifs
    · unfold nPar
      have h1 : ((((prodTup (dPos t l) * Z : ℕ) : ℤ) - ((prodTup (dPos t l') * Z' : ℕ) : ℤ)).natAbs : ℝ)
          ≤ (prodTup (dPos t l) * Z : ℕ) + (prodTup (dPos t l') * Z' : ℕ) := by
        have := Int.natAbs_sub_le ((prodTup (dPos t l) * Z : ℕ) : ℤ) ((prodTup (dPos t l') * Z' : ℕ) : ℤ)
        simp only [Int.natAbs_natCast] at this
        exact_mod_cast this
      have h2 : ((prodTup (dPos t l) * Z : ℕ) : ℝ) + (prodTup (dPos t l') * Z' : ℕ)
          ≤ 2 * (P ^ (O.J.card * O.nA) * P) := by
        push_cast
        have a1 : (prodTup (dPos t l) : ℝ) * Z ≤ P ^ (O.J.card * O.nA) * P :=
          mul_le_mul hd hz (Nat.cast_nonneg _) hPn
        have a2 : (prodTup (dPos t l') : ℝ) * Z' ≤ P ^ (O.J.card * O.nA) * P :=
          mul_le_mul hd' hz' (Nat.cast_nonneg _) hPn
        linarith
      push_cast
      have h3 : (((((prodTup (dPos t l) * Z : ℕ) : ℤ) - ((prodTup (dPos t l') * Z' : ℕ) : ℤ)).natAbs : ℝ)
          * ((∏ i : (O.J \ I : Finset ℕ), tf i : ℕ) : ℝ)) ≤ 2 * (P ^ (O.J.card * O.nA) * P) * P :=
        mul_le_mul (h1.trans h2) hT (Nat.cast_nonneg _) (by positivity)
      push_cast at h3
      linarith
    · positivity
  unfold numPar
  calc ∑ l : O.J → Fin (O.nA + 1), ∑ l' : O.J → Fin (O.nA + 1),
        ∑ Z ∈ O.prodsZ I (I.sup id), ∑ Z' ∈ O.prodsZ I (I.sup id),
          (if prodTup (dPos t l) * Z ≠ prodTup (dPos t l') * Z' then
            ((O.nPar t l l' Z Z' (∏ i : (O.J \ I : Finset ℕ), tf i) : ℕ) : ℝ) + 1 else 0)
      ≤ ∑ _l : O.J → Fin (O.nA + 1), ∑ _l' : O.J → Fin (O.nA + 1),
        ∑ _Z ∈ O.prodsZ I (I.sup id), ∑ _Z' ∈ O.prodsZ I (I.sup id),
          (2 * (P ^ (O.J.card * O.nA) * P) * P + 1) :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun l' _ =>
          Finset.sum_le_sum fun Z hZ => Finset.sum_le_sum fun Z' hZ' => hterm l l' Z Z' hZ hZ'
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        ring

/-- **num2**: `num2 t ≤ 2^k·e^{S/4}·(nA+1)^{2k}·P²·(2·P^{k·nA}·P·P + 1)`, P = e^{2S}. -/
theorem num2_le (hV : ∀ i ∈ O.J, 0 < O.Vi i) (hsp : ∀ i ∈ O.J, ∀ j ∈ O.J, i < j → i + 3 ≤ j)
    (hJ1 : ∀ j ∈ O.J, 1 ≤ j) (hx : 1 ≤ O.x) {S : ℝ} (hS : ∑ i ∈ O.J, lam O.α O.x i ≤ S)
    {t : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1)) :
    O.num2 t ≤ 2 ^ O.J.card * (Real.exp (S / 4) * (((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) *
      Real.exp (2 * S) ^ 2 *
        (2 * (Real.exp (2 * S) ^ (O.J.card * O.nA) * Real.exp (2 * S)) * Real.exp (2 * S) + 1))) := by
  set P := Real.exp (2 * S) with hP
  set B := ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) * P ^ 2 *
    (2 * (P ^ (O.J.card * O.nA) * P) * P + 1) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold num2
  have hI : ∀ I ∈ O.J.powerset.filter (fun I => I.Nonempty),
      Real.exp (lam O.α O.x (I.sup id) / 4) * ∑ tf ∈ O.escT I, O.pesoTf I tf * O.numPar I t tf
        ≤ Real.exp (S / 4) * B := by
    intro I hI
    obtain ⟨hIJ', hIne⟩ := Finset.mem_filter.mp hI
    have hIJ : I ⊆ O.J := Finset.mem_powerset.mp hIJ'
    have hsupJ : I.sup id ∈ O.J := hIJ (sup_mem_I hIne)
    have hcard : ((O.prodsZ I (I.sup id)).card : ℝ) ≤ P := by
      refine (card_prodsZ_le hsp hJ1 hx hIJ hIne).trans (Real.exp_le_exp.mpr ?_)
      have := lam_le_S hx hS hsupJ
      have h0 : 0 ≤ lam O.α O.x (I.sup id) := by
        unfold lam; have := Real.rpow_nonneg (Real.log_nonneg hx) O.α; positivity
      linarith
    have hnp : ∀ tf ∈ O.escT I, O.numPar I t tf ≤ B := by
      intro tf htf
      refine (numPar_le hx hS hIJ ht htf).trans ?_
      rw [hB]
      have h2 : ((O.prodsZ I (I.sup id)).card : ℝ) ^ 2 ≤ P ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
      gcongr
    have hin : ∑ tf ∈ O.escT I, O.pesoTf I tf * O.numPar I t tf ≤ B := by
      calc ∑ tf ∈ O.escT I, O.pesoTf I tf * O.numPar I t tf
          ≤ ∑ tf ∈ O.escT I, O.pesoTf I tf * B :=
            Finset.sum_le_sum fun tf htf =>
              mul_le_mul_of_nonneg_left (hnp tf htf) (pesoTf_nonneg hV I tf)
        _ = B := by rw [← Finset.sum_mul, soma_pesoTf hV I, one_mul]
    have hl : Real.exp (lam O.α O.x (I.sup id) / 4) ≤ Real.exp (S / 4) :=
      Real.exp_le_exp.mpr (by linarith [lam_le_S hx hS hsupJ])
    exact mul_le_mul hl hin (by
      exact Finset.sum_nonneg fun tf _ => mul_nonneg (pesoTf_nonneg hV I tf) (by
        unfold numPar
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
      (Real.exp_pos _).le
  have hcardI : ((O.J.powerset.filter (fun I => I.Nonempty)).card : ℝ) ≤ 2 ^ O.J.card := by
    have : (O.J.powerset.filter (fun I => I.Nonempty)).card ≤ 2 ^ O.J.card := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_powerset]
    exact_mod_cast this
  calc ∑ I ∈ O.J.powerset.filter (fun I => I.Nonempty),
        Real.exp (lam O.α O.x (I.sup id) / 4) * ∑ tf ∈ O.escT I, O.pesoTf I tf * O.numPar I t tf
      ≤ ∑ _I ∈ O.J.powerset.filter (fun I => I.Nonempty), Real.exp (S / 4) * B :=
        Finset.sum_le_sum hI
    _ = ((O.J.powerset.filter (fun I => I.Nonempty)).card : ℝ) * (Real.exp (S / 4) * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ O.J.card * (Real.exp (S / 4) * B) :=
        mul_le_mul_of_nonneg_right hcardI (by positivity)

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.num1_le
#print axioms H1Lichtman.DadosOp.numPar_le
#print axioms H1Lichtman.DadosOp.num2_le
