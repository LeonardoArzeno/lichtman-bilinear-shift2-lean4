/-
# A cota (9.17) de Lichtman: comprimento total dos r ruins   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3" e "pode continuar". Este arquivo fecha a conta numérica
  de (9.17) (Lichtman, arXiv 2611.28392, §9.3) na forma por intervalos de H13BomEstado: o número de
  produtos Z é no máximo e^{2λ_{i*}/7} porque os índices de J têm folga ≥ 3 (razão ≥ 8 entre os λ),
  e o comprimento total dos intervalos que cobrem os r ruins é exponencialmente pequeno.

DEFINIÇÕES
  nenhuma nova (len1, len2, prodsZ em H13BomEstado; lam, Pint em cota_vazamento).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `card_Pint_le` : #𝒫_i ≤ e^{2λ_i}.
  * `soma_geom_espacada` : se S ⊆ ℕ tem folga ≥ 3 entre elementos e todo i ∈ S tem i + 3 ≤ m,
        então Σ_{i ∈ S} 2^i ≤ 2^m/7.
  * `soma_lam_erase` : para I ⊆ J não vazio (J com folga ≥ 3 e índices ≥ 1), i* = max I,
        Σ_{i ∈ I∖{i*}} λ_i ≤ λ_{i*}/7.
  * `card_prodsZ_le` : #prodsZ(I) ≤ e^{2λ_{i*}/7}.
  * `len2_le_exp` : len2 t ≤ Σ_I 400·(nA+1)^{2k}·e^{−5λ_{i*}/28}.
  * `cota_917` : se Y > 0, V_i > 0, x ≥ 1, J com folga ≥ 3 e índices ≥ 1, e t é família de tuplas,
        len1 t + len2 t ≤ 4·(nA+1)^k·Y^{−1/2} + 2^k·400·(nA+1)^{2k}·e^{−(5/28)(ln x)^α}
    (o comprimento ponderado total dos intervalos de r em que o estado pode ser ruim — (9.17)).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * folga ≥ 3 e índices ≥ 1: as condições de J em `MenoresReduzida` (H1Reducao); são as de
    Lichtman (3.1) com r_sep = 8.
-/
import H13BomEstado
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Contagens -/

theorem card_Pint_le (α x : ℝ) (j : ℕ) :
    ((Pint α x j).card : ℝ) ≤ Real.exp (2 * lam α x j) := by
  have h1 : (Pint α x j).card ≤ ⌊Real.exp (2 * lam α x j)⌋₊ := by
    unfold Pint
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]; omega
  calc ((Pint α x j).card : ℝ) ≤ (⌊Real.exp (2 * lam α x j)⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ Real.exp (2 * lam α x j) := Nat.floor_le (Real.exp_pos _).le

/-- **Soma geométrica com folga 3**: `Σ_{i ∈ S} 2^i ≤ 2^m/7`. -/
theorem soma_geom_espacada (S : Finset ℕ) :
    ∀ m : ℕ, (∀ i ∈ S, i + 3 ≤ m) → (∀ i ∈ S, ∀ j ∈ S, i < j → i + 3 ≤ j) →
      ∑ i ∈ S, (2 : ℝ) ^ i ≤ 2 ^ m / 7 := by
  induction S using Finset.induction_on_max with
  | empty => intro m _ _; simp; positivity
  | insert a s hlt ih =>
    intro m hm hsp
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.sum_insert ha]
    have ham : a + 3 ≤ m := hm a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, i + 3 ≤ a := fun i hi =>
      hsp i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s) (hlt i hi)
    have hsp' : ∀ i ∈ s, ∀ j ∈ s, i < j → i + 3 ≤ j := fun i hi j hj hij =>
      hsp i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have h1 := ih a hs hsp'
    have h2 : (2 : ℝ) ^ (a + 3) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) ham
    have h3 : (2 : ℝ) ^ (a + 3) = 8 * 2 ^ a := by rw [pow_add]; norm_num; ring
    linarith

namespace DadosOp

variable {O : DadosOp}

/-- `i* = max I` está em `I` e domina `I`. -/
theorem sup_mem_I {I : Finset ℕ} (hI : I.Nonempty) : I.sup id ∈ I := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup I hI id
  rw [he]; exact hi

/-- **A soma dos λ abaixo de i*** é no máximo `λ_{i*}/7`. -/
theorem soma_lam_erase (hsp : ∀ i ∈ O.J, ∀ j ∈ O.J, i < j → i + 3 ≤ j)
    (hJ1 : ∀ j ∈ O.J, 1 ≤ j) (hx : 1 ≤ O.x) {I : Finset ℕ} (hIJ : I ⊆ O.J) (hI : I.Nonempty) :
    ∑ i ∈ I.erase (I.sup id), lam O.α O.x i ≤ lam O.α O.x (I.sup id) / 7 := by
  set ist := I.sup id with hist
  have hist_mem : ist ∈ I := sup_mem_I hI
  have hLa : 0 ≤ (Real.log O.x) ^ O.α := Real.rpow_nonneg (Real.log_nonneg hx) _
  have hS : ∀ i ∈ I.erase ist, i + 3 ≤ ist := by
    intro i hi
    obtain ⟨hne, hiI⟩ := Finset.mem_erase.mp hi
    have hle : i ≤ ist := Finset.le_sup (f := id) hiI
    exact hsp i (hIJ hiI) ist (hIJ hist_mem) (lt_of_le_of_ne hle hne)
  have hsp' : ∀ i ∈ I.erase ist, ∀ j ∈ I.erase ist, i < j → i + 3 ≤ j := fun i hi j hj hij =>
    hsp i (hIJ (Finset.mem_of_mem_erase hi)) j (hIJ (Finset.mem_of_mem_erase hj)) hij
  have hgeo := soma_geom_espacada (I.erase ist) ist hS hsp'
  have hist1 : 1 ≤ ist := hJ1 ist (hIJ hist_mem)
  have e1 : ∀ i ∈ I.erase ist, lam O.α O.x i = (Real.log O.x) ^ O.α / 2 * (2 : ℝ) ^ i := by
    intro i hi
    have hi1 : 1 ≤ i := hJ1 i (hIJ (Finset.mem_of_mem_erase hi))
    unfold lam
    have : (2 : ℝ) ^ i = 2 * 2 ^ (i - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; ring
  have e2 : lam O.α O.x ist = (Real.log O.x) ^ O.α / 2 * (2 : ℝ) ^ ist := by
    unfold lam
    have : (2 : ℝ) ^ ist = 2 * 2 ^ (ist - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; ring
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, e2]
  have h0 : 0 ≤ (Real.log O.x) ^ O.α / 2 := by positivity
  calc (Real.log O.x) ^ O.α / 2 * ∑ i ∈ I.erase ist, (2 : ℝ) ^ i
      ≤ (Real.log O.x) ^ O.α / 2 * (2 ^ ist / 7) := mul_le_mul_of_nonneg_left hgeo h0
    _ = (Real.log O.x) ^ O.α / 2 * 2 ^ ist / 7 := by ring

/-- **#Z ≤ e^{2λ_{i*}/7}.** -/
theorem card_prodsZ_le (hsp : ∀ i ∈ O.J, ∀ j ∈ O.J, i < j → i + 3 ≤ j)
    (hJ1 : ∀ j ∈ O.J, 1 ≤ j) (hx : 1 ≤ O.x) {I : Finset ℕ} (hIJ : I ⊆ O.J) (hI : I.Nonempty) :
    ((O.prodsZ I (I.sup id)).card : ℝ) ≤ Real.exp (2 * lam O.α O.x (I.sup id) / 7) := by
  unfold prodsZ
  have h1 : ((Fintype.piFinset (fun i : (I.erase (I.sup id) : Finset ℕ) => Pint O.α O.x i)).image
      (fun z => ∏ i, z i)).card
        ≤ ∏ i : (I.erase (I.sup id) : Finset ℕ), (Pint O.α O.x i).card :=
    Finset.card_image_le.trans (by rw [Fintype.card_piFinset])
  have h2 : (∏ i : (I.erase (I.sup id) : Finset ℕ), ((Pint O.α O.x i).card : ℝ))
      ≤ ∏ i : (I.erase (I.sup id) : Finset ℕ), Real.exp (2 * lam O.α O.x i) :=
    Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => card_Pint_le _ _ _)
  have h3 : (∏ i : (I.erase (I.sup id) : Finset ℕ), Real.exp (2 * lam O.α O.x i))
      = Real.exp (2 * ∑ i ∈ I.erase (I.sup id), lam O.α O.x i) := by
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_coe_sort (I.erase (I.sup id)) (fun i => 2 * lam O.α O.x i)
  have h4 := soma_lam_erase hsp hJ1 hx hIJ hI
  calc (((Fintype.piFinset (fun i : (I.erase (I.sup id) : Finset ℕ) => Pint O.α O.x i)).image
        (fun z => ∏ i, z i)).card : ℝ)
      ≤ ∏ i : (I.erase (I.sup id) : Finset ℕ), ((Pint O.α O.x i).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ Real.exp (2 * ∑ i ∈ I.erase (I.sup id), lam O.α O.x i) := h2.trans h3.le
    _ ≤ Real.exp (2 * lam O.α O.x (I.sup id) / 7) := by
        apply Real.exp_le_exp.mpr; linarith

/-- **len2 com #Z ≤ e^{2λ/7}**: `len2 t ≤ Σ_I 400·(nA+1)^{2k}·e^{−5λ_{i*}/28}`. -/
theorem len2_le_exp (hV : ∀ i ∈ O.J, 0 < O.Vi i) (hsp : ∀ i ∈ O.J, ∀ j ∈ O.J, i < j → i + 3 ≤ j)
    (hJ1 : ∀ j ∈ O.J, 1 ≤ j) (hx : 1 ≤ O.x) (t : O.J → Fin (O.nA + 1) → ℕ) :
    O.len2 t ≤ ∑ I ∈ O.J.powerset.filter (fun I => I.Nonempty),
      400 * ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) *
        Real.exp (-(5 / 28) * lam O.α O.x (I.sup id)) := by
  refine (len2_le hV t).trans (Finset.sum_le_sum fun I hI => ?_)
  obtain ⟨hIJ, hIne⟩ := Finset.mem_filter.mp hI
  have hIJ' : I ⊆ O.J := Finset.mem_powerset.mp hIJ
  have hZ := card_prodsZ_le hsp hJ1 hx hIJ' hIne
  have hZ0 : (0 : ℝ) ≤ ((O.prodsZ I (I.sup id)).card : ℝ) := Nat.cast_nonneg _
  have hZ2 : ((O.prodsZ I (I.sup id)).card : ℝ) ^ 2
      ≤ Real.exp (2 * lam O.α O.x (I.sup id) / 7) ^ 2 := pow_le_pow_left₀ hZ0 hZ 2
  have e : Real.exp (2 * lam O.α O.x (I.sup id) / 7) ^ 2 *
      Real.exp (-(3 / 4) * lam O.α O.x (I.sup id))
        = Real.exp (-(5 / 28) * lam O.α O.x (I.sup id)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hc : (0 : ℝ) ≤ 400 * ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) := by positivity
  calc 400 * ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) * ((O.prodsZ I (I.sup id)).card : ℝ) ^ 2 *
        Real.exp (-(3 / 4) * lam O.α O.x (I.sup id))
      ≤ 400 * ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) *
          Real.exp (2 * lam O.α O.x (I.sup id) / 7) ^ 2 *
          Real.exp (-(3 / 4) * lam O.α O.x (I.sup id)) := by
        gcongr
    _ = 400 * ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) *
          Real.exp (-(5 / 28) * lam O.α O.x (I.sup id)) := by
        rw [mul_assoc, e]

/-- **(9.17)**: o comprimento ponderado total dos intervalos de `r` em que o estado pode ser ruim. -/
theorem cota_917 (hY : 0 < O.Y) (hV : ∀ i ∈ O.J, 0 < O.Vi i)
    (hsp : ∀ i ∈ O.J, ∀ j ∈ O.J, i < j → i + 3 ≤ j) (hJ1 : ∀ j ∈ O.J, 1 ≤ j) (hx : 1 ≤ O.x)
    {t : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1)) :
    O.len1 t + O.len2 t
      ≤ 4 * ((O.nA + 1 : ℕ) : ℝ) ^ O.J.card * O.Y ^ (-(1 / 2 : ℝ))
        + 2 ^ O.J.card * (400 * ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) *
          Real.exp (-(5 / 28) * (Real.log O.x) ^ O.α)) := by
  have h1 := len1_le hY ht
  have hY12 : O.Y ^ (1 / 5 : ℝ) * O.Y ^ (-(7 / 10 : ℝ)) = O.Y ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hY]; norm_num
  have h1' : O.len1 t ≤ 4 * ((O.nA + 1 : ℕ) : ℝ) ^ O.J.card * O.Y ^ (-(1 / 2 : ℝ)) := by
    rw [← hY12]; linarith [h1]
  have h2 := len2_le_exp hV hsp hJ1 hx t
  have hLa : 0 ≤ (Real.log O.x) ^ O.α := Real.rpow_nonneg (Real.log_nonneg hx) _
  have hc : (0 : ℝ) ≤ 400 * ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) := by positivity
  have hterm : ∀ I ∈ O.J.powerset.filter (fun I => I.Nonempty),
      400 * ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) * Real.exp (-(5 / 28) * lam O.α O.x (I.sup id))
        ≤ 400 * ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) *
          Real.exp (-(5 / 28) * (Real.log O.x) ^ O.α) := by
    intro I hI
    obtain ⟨hIJ, hIne⟩ := Finset.mem_filter.mp hI
    have hist1 : 1 ≤ I.sup id := hJ1 _ (Finset.mem_powerset.mp hIJ (sup_mem_I hIne))
    have hlam : (Real.log O.x) ^ O.α ≤ lam O.α O.x (I.sup id) := by
      unfold lam
      have : (1 : ℝ) ≤ 2 ^ (I.sup id - 1) := one_le_pow₀ (by norm_num)
      nlinarith
    refine mul_le_mul_of_nonneg_left ?_ hc
    apply Real.exp_le_exp.mpr; linarith
  have hcard : ((O.J.powerset.filter (fun I => I.Nonempty)).card : ℝ) ≤ 2 ^ O.J.card := by
    have : (O.J.powerset.filter (fun I => I.Nonempty)).card ≤ 2 ^ O.J.card :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_powerset])
    exact_mod_cast this
  have h2' : O.len2 t ≤ 2 ^ O.J.card * (400 * ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) *
      Real.exp (-(5 / 28) * (Real.log O.x) ^ O.α)) := by
    refine h2.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  linarith

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.soma_geom_espacada
#print axioms H1Lichtman.DadosOp.card_prodsZ_le
#print axioms H1Lichtman.DadosOp.len2_le_exp
#print axioms H1Lichtman.DadosOp.cota_917
