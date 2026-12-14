/-
# A linha das arestas de tuplas com memória   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Item (e) da etapa 1.3: a hipótese de linha com memória de
  `soma_nas_le`.

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `pesoT_cota` : (Hip, V_i > 0, D > 0, D ≤ d_l) 0 ≤ pesoT ≤ 1/V.
  * `fcB_prod_zero` : fcB(D × {0}) = fcD(D).
  * `linha_memoria` : (Hip, HipSup, V_i > 0, D > 0, #D ≤ Bm)
        Σ_{t' ∈ Tup} Σ_l kerA(t, t', l)·∏_i fcD(D)(t'(i, l_i)) ≤ ∏_i (1 + Bm/V_i).

HIPÓTESES (não provadas aqui)
  * `Hip`, `HipSup` (dados).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (3.1), (6.1) e §11; `soma_a_prescrita` (H13Cruas).
-/
import H13CaminhosMemoria
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

theorem pesoT_cota {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (hV : ∀ i ∈ O.J, 0 < O.Vi i)
    {Dd : ℝ} (hD : 0 < Dd) {l : O.J → Fin (O.nA + 1)} {t t' : O.J → Fin (O.nA + 1) → ℕ}
    (hD1 : Dd ≤ (prodTup (dPos t l) : ℝ)) :
    0 ≤ O.pesoT Dd l ((0, 0), t) ((0, 0), t') ∧ O.pesoT Dd l ((0, 0), t) ((0, 0), t') ≤ 1 / O.V := by
  have hd0 : (0 : ℝ) < prodTup (dPos t l) := lt_of_lt_of_le hD hD1
  have hVpos : 0 < O.V := Finset.prod_pos (fun i _ => hV i i.2)
  unfold pesoT
  have e1 := H.hη1 (aProd (bPos t' l) / O.Y)
  have e2 := H.hη1 (aProd (bPos t l) / O.Y)
  have e3 := H.hη0 (aProd (bPos t' l) / O.Y)
  have e4 := H.hη0 (aProd (bPos t l) / O.Y)
  have hq : Dd / (prodTup (dPos t l) : ℝ) / O.V ≤ 1 / O.V := by
    apply div_le_div_of_nonneg_right _ hVpos.le
    rw [div_le_one hd0]; exact hD1
  have hq0 : 0 ≤ Dd / (prodTup (dPos t l) : ℝ) / O.V := by positivity
  refine ⟨by positivity, ?_⟩
  calc Dd / (prodTup (dPos t l) : ℝ) / O.V * O.η (aProd (bPos t' l) / O.Y) * O.η (aProd (bPos t l) / O.Y)
      ≤ Dd / (prodTup (dPos t l) : ℝ) / O.V * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left e1 hq0) e2 e4 (by positivity)
    _ ≤ 1 / O.V := by linarith

theorem fcB_prod_zero (D : Finset ℕ) (p : ℕ) : fcB (D ×ˢ {0}) p = fcD D p := by
  unfold fcB fcD
  have : (∃ ℓ, (p, ℓ) ∈ D ×ˢ ({0} : Finset ℕ)) ↔ p ∈ D := by
    constructor
    · rintro ⟨ℓ, h⟩; exact (Finset.mem_product.mp h).1
    · intro h; exact ⟨0, Finset.mem_product.mpr ⟨h, Finset.mem_singleton_self 0⟩⟩
  by_cases h : p ∈ D
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

/-- **A linha com memória**: `Σ_{t' ∈ Tup} Σ_l kerA(t, t', l)·∏_i fcD(D)(t'(i, l_i)) ≤ ∏_i (1 + Bm/V_i)`
para `#D ≤ Bm`. -/
theorem linha_memoria {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) (t : O.J → Fin (O.nA + 1) → ℕ)
    (D : Finset ℕ) {Bm : ℕ} (hDB : D.card ≤ Bm) :
    ∑ t' ∈ O.Tup (O.nA + 1), ∑ l : O.J → Fin (O.nA + 1),
      O.kerA Dd t t' l * ∏ i : O.J, fcD D (t' i (l i)) ≤ ∏ i : O.J, (1 + (Bm : ℝ) / O.Vi i) := by
  classical
  have hk : (0 : ℝ) < (O.nA + 1 : ℝ) ^ O.J.card := by positivity
  set X := ∑ a ∈ Afam O.α O.x O.J, ∏ i : O.J, fcD D (a i) / O.Vi i with hX
  have hcada : ∀ l : O.J → Fin (O.nA + 1), ∑ t' ∈ O.Tup (O.nA + 1),
      O.kerA Dd t t' l * ∏ i : O.J, fcD D (t' i (l i)) ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * X := by
    intro l
    set f := fun t' : O.J → Fin (O.nA + 1) → ℕ => O.kerA Dd t t' l * ∏ i : O.J, fcD D (t' i (l i))
    have s1 : ∑ t' ∈ O.Tup (O.nA + 1), f t' =
        ∑ t' ∈ (O.Tup (O.nA + 1)).filter (fun t' => compat l t t' ∧ Dd ≤ (prodTup (dPos t l) : ℝ)),
          f t' := by
      refine (Finset.sum_filter_of_ne (fun t' _ h => ?_)).symm
      by_contra hn
      apply h
      show O.kerA Dd t t' l * _ = 0
      unfold kerA
      rw [if_neg (fun hc => hn ⟨hc.1, hc.2.1⟩), zero_mul]
    rw [s1, hX, Finset.mul_sum]
    refine Finset.sum_le_sum_of_injOn (fun t' => bPos t' l) ?_ ?_ ?_ ?_
    · intro t1 h1 t2 h2 he
      have c1 := (Finset.mem_filter.mp h1).2.1
      have c2 := (Finset.mem_filter.mp h2).2.1
      have hd : dPos t1 l = dPos t2 l := by rw [c1.1, c2.1]
      have hb : bPos t1 l = bPos t2 l := he
      rw [← ins_bPos_dPos t1 l, ← ins_bPos_dPos t2 l, hb, hd]
    · intro a ha
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ha
      exact bPos_mem_Afam (Finset.mem_filter.mp ht').1 l
    · intro t' ht'
      obtain ⟨_, hc, hD1⟩ := Finset.mem_filter.mp ht'
      have hP := pesoT_cota H hV hD (t' := t') hD1
      have hf0 : 0 ≤ ∏ i : O.J, fcD D (t' i (l i)) := Finset.prod_nonneg (fun _ _ => fcD_nonneg _ _)
      have hkA : O.kerA Dd t t' l ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (1 / O.V) := by
        unfold kerA
        split_ifs
        · rw [abs_of_nonneg hP.1]
          exact mul_le_mul_of_nonneg_left hP.2 (by positivity)
        · have hVpos : 0 < O.V := Finset.prod_pos (fun i _ => hV i i.2)
          positivity
      have e5 : (1 / O.V) * ∏ i : O.J, fcD D (t' i (l i)) = ∏ i : O.J, fcD D (bPos t' l i) / O.Vi i := by
        rw [um_div_V hV, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        unfold bPos; ring
      show O.kerA Dd t t' l * ∏ i : O.J, fcD D (t' i (l i)) ≤
        1 / ((O.nA + 1 : ℝ) ^ O.J.card) * ∏ i : O.J, fcD D (bPos t' l i) / O.Vi i
      rw [← e5, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hkA hf0
    · intro a _ _
      exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ =>
        div_nonneg (fcD_nonneg _ _) (hV i i.2).le))
  have hXb : X ≤ ∏ i : O.J, (1 + (Bm : ℝ) / O.Vi i) := by
    have hP : (D ×ˢ ({0} : Finset ℕ)).card ≤ Bm := by
      rw [Finset.card_product, Finset.card_singleton, mul_one]; exact hDB
    have h := soma_a_prescrita HS hV (D ×ˢ {0}) hP (∅ : Finset O.J) (fun _ => 0) zero_le_one
      (nuP_le_one HS hV)
    simp only [Finset.notMem_empty, ↓reduceIte, mul_one, Finset.prod_empty, Finset.card_empty,
      pow_zero, one_mul, fcB_prod_zero] at h
    exact h
  rw [Finset.sum_comm]
  calc ∑ l : O.J → Fin (O.nA + 1), ∑ t' ∈ O.Tup (O.nA + 1),
        O.kerA Dd t t' l * ∏ i : O.J, fcD D (t' i (l i))
      ≤ ∑ _l : O.J → Fin (O.nA + 1), 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * X :=
        Finset.sum_le_sum (fun l _ => hcada l)
    _ = X := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        field_simp
    _ ≤ _ := hXb

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.linha_memoria
