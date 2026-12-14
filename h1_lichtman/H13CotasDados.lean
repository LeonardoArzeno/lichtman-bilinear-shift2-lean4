/-
# As cotas dos dados em h96_pi: primos nascidos, massa inicial, famílias críticas   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Item (e) da etapa 1.3: as hipóteses Pr, Pr₁, Fc, Q, Δb de `h96_pi`
  e a massa inicial κ·Σ_{Tup} ∏ 1/(t+1).

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `card_bornS`, `card_psH_le` : #nascimentos ≤ k(nA+1) + N·k.
  * `prod_psH_le` : (t_j ∈ Tup, 1 ≤ Pmax, primos de 𝒫_i ≤ Pmax)
        ∏_{psH} p ≤ Pmax^{k(nA+1)+Nk}  e  ∏_{psH}(p+1) ≤ (Pmax+1)^{k(nA+1)+Nk}.
  * `massa_inicial` : (V_i > 0) Σ_{t ∈ Tup} ∏_{i,j} 1/(t(i,j)+1) ≤ V^{nA+1}  (logo κ·massa ≤ 1).
  * `prodTup_le`, `prod_sub_le`, `lam_nonneg`.
  * `famB_cotas` : (HipSup, Y ≥ 1, t ∈ Tup, 1 ≤ Pmax, primos de 𝒫_i ≤ Pmax, #𝒫_i ≤ Pmax)
        #famB(t) ≤ (nA+1)^k·Y^{1/5} + 2^k·Pmax^k·(nA+1)^{2k}·Pmax^{2k},
        |q| ≤ Y^{1/5}·Pmax^{k·nA} + 2·Pmax^{k·nA}·Pmax^{2k},  |δ| ≤ 100.
  * `Pint_le_exp`, `card_Pint_le_exp`, `Pmax_exp` : com λ_j ≤ λmax em J, Pmax = e^{2λmax} serve.

HIPÓTESES (não provadas aqui)
  * `HipSup` (dados).

DE ONDE VÊM AS HIPÓTESES
  * Dados de Lichtman §§9–11; 𝒫_j = primos em (e^{λ_j}, e^{2λ_j}].
-/
import H13H96Pi
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. Os primos nascidos -/

theorem card_bornS {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ))
    (g : Fin N → (O.J → Fin (O.nA + 1))) :
    (bornS t g).card ≤ O.J.card * (O.nA + 1) + N * O.J.card := by
  classical
  unfold bornS
  rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have : (Finset.univ.filter (fun ei : Fin N × O.J => ¬ pendS t g ei.1 (arrS t g ei.1 ei.2))).card
      ≤ N * O.J.card := by
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  omega

theorem mem_psH_le {N : ℕ} {t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)}
    (ht : ∀ j, t j ∈ O.Tup (O.nA + 1)) (g : Fin N → (O.J → Fin (O.nA + 1))) {Pmax : ℝ}
    (hP : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, (p : ℝ) ≤ Pmax) : ∀ p ∈ psH t g, (p : ℝ) ≤ Pmax := by
  intro p hp
  unfold psH at hp
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hp
  rcases b with ⟨i, j⟩ | ⟨e, i⟩
  · exact hP i i.2 _ (((mem_Tup.mp (ht 0)) i).1 j)
  · exact hP i i.2 _ (((mem_Tup.mp (ht e.succ)) i).1 (g e i))

theorem card_psH_le {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ))
    (g : Fin N → (O.J → Fin (O.nA + 1))) :
    (psH t g).card ≤ O.J.card * (O.nA + 1) + N * O.J.card :=
  le_trans Finset.card_image_le (card_bornS t g)

/-- **O produto dos primos nascidos**: `∏_{psH} p ≤ Pmax^{k(nA+1) + N·k}`. -/
theorem prod_psH_le {N : ℕ} {t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)}
    (ht : ∀ j, t j ∈ O.Tup (O.nA + 1)) (g : Fin N → (O.J → Fin (O.nA + 1))) {Pmax : ℝ}
    (h1 : 1 ≤ Pmax) (hP : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, (p : ℝ) ≤ Pmax) :
    (∏ p ∈ psH t g, (p : ℝ)) ≤ Pmax ^ (O.J.card * (O.nA + 1) + N * O.J.card) ∧
      (∏ p ∈ psH t g, ((p : ℝ) + 1)) ≤ (Pmax + 1) ^ (O.J.card * (O.nA + 1) + N * O.J.card) := by
  have hm := mem_psH_le ht g hP
  have hc := card_psH_le t g
  constructor
  · calc (∏ p ∈ psH t g, (p : ℝ)) ≤ Pmax ^ (psH t g).card :=
          by rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) (fun p hp => hm p hp)
      _ ≤ _ := pow_le_pow_right₀ h1 hc
  · calc (∏ p ∈ psH t g, ((p : ℝ) + 1)) ≤ (Pmax + 1) ^ (psH t g).card :=
          by rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => by linarith [hm p hp])
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hc

/-! ## 2. A massa inicial -/

/-- **`Σ_{t ∈ Tup} ∏_{i,j} 1/(t(i,j)+1) ≤ V^{nA+1}`**. -/
theorem massa_inicial (hV : ∀ i ∈ O.J, 0 < O.Vi i) :
    (∑ t ∈ O.Tup (O.nA + 1), ∏ i : O.J, ∏ j : Fin (O.nA + 1), (1 / ((t i j : ℝ) + 1)))
      ≤ O.V ^ (O.nA + 1) := by
  classical
  have hsub : O.Tup (O.nA + 1) ⊆ Fintype.piFinset (fun i : O.J =>
      Fintype.piFinset (fun _ : Fin (O.nA + 1) => Pint O.α O.x i)) := by
    intro t ht
    refine Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mpr (fun j => ?_))
    exact ((mem_Tup.mp ht) i).1 j
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ =>
    Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity)))) ?_
  rw [← Finset.prod_univ_sum (fun i : O.J => Fintype.piFinset (fun _ : Fin (O.nA + 1) => Pint O.α O.x i)) (fun i r => ∏ j : Fin (O.nA + 1), (1 / ((r j : ℝ) + 1)))]
  unfold V
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun _ _ =>
    Finset.prod_nonneg (fun _ _ => by positivity))) (fun i _ => ?_)
  rw [← Finset.prod_univ_sum (fun _ : Fin (O.nA + 1) => Pint O.α O.x i) (fun _ p => 1 / ((p : ℝ) + 1))]
  calc ∏ _j : Fin (O.nA + 1), ∑ p ∈ Pint O.α O.x i, (1 / ((p : ℝ) + 1))
      ≤ ∏ _j : Fin (O.nA + 1), O.Vi i := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
          (fun _ _ => ?_)
        unfold Vi
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hp1 : (1 : ℝ) ≤ p := by
          have := (prime_of_mem_Pint hp).one_lt
          exact_mod_cast this.le
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
    _ = O.Vi i ^ (O.nA + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## 3. As famílias críticas -/

theorem prodTup_le {n : ℕ} {t : O.J → Fin n → ℕ} (ht : t ∈ O.Tup n) {Pmax : ℝ}
    (hP : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, (p : ℝ) ≤ Pmax) :
    (prodTup t : ℝ) ≤ Pmax ^ (O.J.card * n) := by
  unfold prodTup
  push_cast
  calc ∏ i : O.J, ∏ l : Fin n, (t i l : ℝ) ≤ ∏ _i : O.J, ∏ _l : Fin n, Pmax :=
        Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
          (fun i _ => Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
            (fun l _ => hP i i.2 _ (((mem_Tup.mp ht) i).1 l)))
    _ = Pmax ^ (O.J.card * n) := by
        rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_coe, ← pow_mul, mul_comm]

theorem prod_sub_le {s : Finset ℕ} (hs : s ⊆ O.J) (z : s → ℕ) {Pmax : ℝ} (h1 : 1 ≤ Pmax)
    (hz : ∀ i : s, (z i : ℝ) ≤ Pmax) : ((∏ i : s, z i : ℕ) : ℝ) ≤ Pmax ^ O.J.card := by
  push_cast
  calc ∏ i : s, (z i : ℝ) ≤ ∏ _i : s, Pmax :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hz i)
    _ = Pmax ^ s.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    _ ≤ Pmax ^ O.J.card := pow_le_pow_right₀ h1 (Finset.card_le_card hs)

theorem lam_nonneg (hx : 1 ≤ O.x) (j : ℕ) : 0 ≤ lam O.α O.x j := by
  unfold lam
  have : 0 ≤ Real.log O.x := Real.log_nonneg hx
  have : 0 ≤ (Real.log O.x) ^ O.α := Real.rpow_nonneg this _
  positivity

/-- **As famílias críticas de uma tupla**: tamanhos, frequências e larguras. -/
theorem famB_cotas (HS : O.HipSup) (hY1 : 1 ≤ O.Y) {t : O.J → Fin (O.nA + 1) → ℕ}
    (ht : t ∈ O.Tup (O.nA + 1)) {Pmax : ℝ} (h1 : 1 ≤ Pmax)
    (hP : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, (p : ℝ) ≤ Pmax)
    (hPc : ∀ i ∈ O.J, ((Pint O.α O.x i).card : ℝ) ≤ Pmax) :
    ((O.famB t).card : ℝ) ≤ (O.nA + 1 : ℝ) ^ O.J.card * O.Y ^ (1 / 5 : ℝ) +
        2 ^ O.J.card * (Pmax ^ O.J.card * ((O.nA + 1 : ℝ) ^ (2 * O.J.card) * (Pmax ^ O.J.card) ^ 2)) ∧
      ∀ p ∈ O.famB t, |p.1| ≤ O.Y ^ (1 / 5 : ℝ) * Pmax ^ (O.J.card * O.nA) +
          2 * (Pmax ^ (O.J.card * O.nA) * Pmax ^ O.J.card * Pmax ^ O.J.card) ∧ |p.2| ≤ 100 := by
  classical
  have hY5 : 0 ≤ O.Y ^ (1 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hd : ∀ l, (prodTup (dPos t l) : ℝ) ≤ Pmax ^ (O.J.card * O.nA) :=
    fun l => prodTup_le (dPos_mem_Tup ht l) hP
  have hPk0 : (0 : ℝ) ≤ Pmax ^ (O.J.card * O.nA) := by positivity
  have hY7 : O.Y ^ (-(7 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by norm_num)
  have hY70 : 0 ≤ O.Y ^ (-(7 / 10 : ℝ)) := Real.rpow_nonneg (by linarith) _
  -- família 1
  have c1 : ((O.fam1 t).card : ℝ) ≤ (O.nA + 1 : ℝ) ^ O.J.card * O.Y ^ (1 / 5 : ℝ) := by
    have h : (O.fam1 t).card ≤ (O.nA + 1) ^ O.J.card * ⌊O.Y ^ (1 / 5 : ℝ)⌋₊ := by
      unfold fam1
      refine le_trans Finset.card_image_le (le_of_eq ?_)
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
        Nat.card_Icc, Nat.add_sub_cancel]
    calc ((O.fam1 t).card : ℝ) ≤ (((O.nA + 1) ^ O.J.card * ⌊O.Y ^ (1 / 5 : ℝ)⌋₊ : ℕ) : ℝ) := by
          exact_mod_cast h
      _ ≤ _ := by
          push_cast
          exact mul_le_mul_of_nonneg_left (Nat.floor_le hY5) (by positivity)
  have b1 : ∀ p ∈ O.fam1 t, |p.1| ≤ O.Y ^ (1 / 5 : ℝ) * Pmax ^ (O.J.card * O.nA) ∧ |p.2| ≤ 100 := by
    intro p hp
    unfold fam1 at hp
    obtain ⟨⟨l, m⟩, hm, rfl⟩ := Finset.mem_image.mp hp
    have hm' := (Finset.mem_product.mp hm).2
    obtain ⟨_, hm2⟩ := Finset.mem_Icc.mp hm'
    have hmY : ((m : ℕ) : ℝ) ≤ O.Y ^ (1 / 5 : ℝ) := le_trans (by exact_mod_cast hm2) (Nat.floor_le hY5)
    simp only
    constructor
    · rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul hmY (hd l) (Nat.cast_nonneg _) hY5
    · rw [abs_of_nonneg hY70]; linarith
  -- família 2
  have c2 : ((O.fam2 t).card : ℝ) ≤
      2 ^ O.J.card * (Pmax ^ O.J.card * ((O.nA + 1 : ℝ) ^ (2 * O.J.card) * (Pmax ^ O.J.card) ^ 2)) := by
    unfold fam2
    have hZ : ∀ I ∈ O.J.powerset, ((O.prodsZ I (I.sup id)).card : ℝ) ≤ Pmax ^ O.J.card := by
      intro I hI
      unfold prodsZ
      refine le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_
      rw [Fintype.card_piFinset]
      push_cast
      calc ∏ i : (I.erase (I.sup id) : Finset ℕ), ((Pint O.α O.x i).card : ℝ)
          ≤ ∏ _i : (I.erase (I.sup id) : Finset ℕ), Pmax :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ =>
              hPc i (Finset.mem_powerset.mp hI (Finset.mem_of_mem_erase i.2)))
        _ = Pmax ^ (I.erase (I.sup id)).card := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        _ ≤ Pmax ^ O.J.card := pow_le_pow_right₀ h1 (le_trans (Finset.card_erase_le)
            (Finset.card_le_card (Finset.mem_powerset.mp hI)))
    have hT : ∀ I ∈ O.J.powerset, ((O.escT I).card : ℝ) ≤ Pmax ^ O.J.card := by
      intro I _
      unfold escT
      rw [Fintype.card_piFinset]
      push_cast
      calc ∏ i : (O.J \ I : Finset ℕ), ((Pint O.α O.x i).card : ℝ)
          ≤ ∏ _i : (O.J \ I : Finset ℕ), Pmax :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ =>
              hPc i (Finset.mem_sdiff.mp i.2).1)
        _ = Pmax ^ (O.J \ I).card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        _ ≤ Pmax ^ O.J.card := pow_le_pow_right₀ h1 (Finset.card_le_card Finset.sdiff_subset)
    refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
    rw [Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum (g := fun _ => Pmax ^ O.J.card *
      ((O.nA + 1 : ℝ) ^ (2 * O.J.card) * (Pmax ^ O.J.card) ^ 2)) (fun I hI => ?_)) (le_of_eq ?_)
    · refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
      rw [Nat.cast_sum]
      refine le_trans (Finset.sum_le_sum (g := fun _ =>
        ((O.nA + 1 : ℝ) ^ (2 * O.J.card) * (Pmax ^ O.J.card) ^ 2)) (fun tf _ => ?_)) ?_
      · refine le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_
        rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        push_cast
        have hz := hZ I hI
        have hz0 : (0 : ℝ) ≤ (O.prodsZ I (I.sup id)).card := Nat.cast_nonneg _
        rw [show ((O.nA : ℝ) + 1) ^ (2 * O.J.card) = ((O.nA : ℝ) + 1) ^ O.J.card *
          ((O.nA : ℝ) + 1) ^ O.J.card by rw [two_mul, pow_add]]
        have hk0 : (0 : ℝ) ≤ ((O.nA : ℝ) + 1) ^ O.J.card := by positivity
        rw [sq]
        have := mul_le_mul hz hz hz0 (by positivity)
        nlinarith [mul_nonneg hk0 hk0]
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hT I hI) (by positivity)
    · rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring
  have b2 : ∀ p ∈ O.fam2 t, |p.1| ≤ 2 * (Pmax ^ (O.J.card * O.nA) * Pmax ^ O.J.card * Pmax ^ O.J.card) ∧
      |p.2| ≤ 100 := by
    intro p hp
    unfold fam2 at hp
    obtain ⟨I, hI, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨tf, htf, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨⟨⟨l, l'⟩, Z, Z'⟩, hm, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, hZ⟩ := Finset.mem_product.mp hm
    obtain ⟨hZ1, hZ2⟩ := Finset.mem_product.mp hZ
    have hIJ := Finset.mem_powerset.mp hI
    have hZb : ∀ W ∈ O.prodsZ I (I.sup id), (W : ℝ) ≤ Pmax ^ O.J.card := by
      intro W hW
      unfold prodsZ at hW
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hW
      exact prod_sub_le (s := I.erase (I.sup id)) (subset_trans (Finset.erase_subset _ _) hIJ) z h1
        (fun i => hP i (hIJ (Finset.mem_of_mem_erase i.2)) _ (Fintype.mem_piFinset.mp hz i))
    have hTb : ((∏ i : (O.J \ I : Finset ℕ), tf i : ℕ) : ℝ) ≤ Pmax ^ O.J.card := by
      unfold escT at htf
      exact prod_sub_le (s := O.J \ I) Finset.sdiff_subset tf h1
        (fun i => hP i (Finset.mem_sdiff.mp i.2).1 _ (Fintype.mem_piFinset.mp htf i))
    simp only
    constructor
    · rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((∏ i : (O.J \ I : Finset ℕ), tf i : ℕ) : ℝ) from Nat.cast_nonneg _)]
      have e1 : (((prodTup (dPos t l) * Z : ℕ) : ℝ)) ≤ Pmax ^ (O.J.card * O.nA) * Pmax ^ O.J.card := by
        push_cast; exact mul_le_mul (hd l) (hZb Z hZ1) (Nat.cast_nonneg _) hPk0
      have e2 : (((prodTup (dPos t l') * Z' : ℕ) : ℝ)) ≤ Pmax ^ (O.J.card * O.nA) * Pmax ^ O.J.card := by
        push_cast; exact mul_le_mul (hd l') (hZb Z' hZ2) (Nat.cast_nonneg _) hPk0
      have e3 : |(((prodTup (dPos t l) * Z : ℕ) : ℝ)) - (((prodTup (dPos t l') * Z' : ℕ) : ℝ))| ≤
          2 * (Pmax ^ (O.J.card * O.nA) * Pmax ^ O.J.card) := by
        rw [abs_le]; constructor <;> nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((prodTup (dPos t l) * Z : ℕ) : ℝ)),
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((prodTup (dPos t l') * Z' : ℕ) : ℝ))]
      calc |(((prodTup (dPos t l) * Z : ℕ) : ℝ)) - (((prodTup (dPos t l') * Z' : ℕ) : ℝ))| *
            ((∏ i : (O.J \ I : Finset ℕ), tf i : ℕ) : ℝ)
          ≤ 2 * (Pmax ^ (O.J.card * O.nA) * Pmax ^ O.J.card) * Pmax ^ O.J.card :=
            mul_le_mul e3 hTb (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    · have hl := lam_nonneg HS.hx (I.sup id)
      rw [abs_of_nonneg (by positivity)]
      have : Real.exp (-lam O.α O.x (I.sup id)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
  unfold famB
  constructor
  · refine le_trans (Nat.cast_le.mpr (Finset.card_union_le _ _)) ?_
    push_cast
    linarith
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨a, b⟩ := b1 p h
      refine ⟨by nlinarith [abs_nonneg p.1, (by positivity : (0 : ℝ) ≤ 2 * (Pmax ^ (O.J.card * O.nA) *
        Pmax ^ O.J.card * Pmax ^ O.J.card))], b⟩
    · obtain ⟨a, b⟩ := b2 p h
      refine ⟨by nlinarith [mul_nonneg hY5 hPk0], b⟩

/-! ## 4. Os primos de 𝒫_j -/

theorem Pint_le_exp {j p : ℕ} (hp : p ∈ Pint O.α O.x j) :
    (p : ℝ) ≤ Real.exp (2 * lam O.α O.x j) := by
  unfold Pint at hp
  obtain ⟨h1, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, h2⟩ := Finset.mem_Icc.mp h1
  exact le_trans (by exact_mod_cast h2) (Nat.floor_le (Real.exp_pos _).le)

theorem card_Pint_le_exp (j : ℕ) :
    ((Pint O.α O.x j).card : ℝ) ≤ Real.exp (2 * lam O.α O.x j) := by
  unfold Pint
  have h := Finset.card_filter_le (Finset.Icc 1 ⌊Real.exp (2 * lam O.α O.x j)⌋₊)
    (fun p => p.Prime ∧ Real.exp (lam O.α O.x j) < p)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact le_trans (by exact_mod_cast h) (Nat.floor_le (Real.exp_pos _).le)

/-- Com `λ_j ≤ λmax` para `j ∈ J`, `Pmax = e^{2λmax}` serve nas cotas dos dados. -/
theorem Pmax_exp {lmax : ℝ} (hl : ∀ j ∈ O.J, lam O.α O.x j ≤ lmax) :
    (∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, (p : ℝ) ≤ Real.exp (2 * lmax)) ∧
      (∀ i ∈ O.J, ((Pint O.α O.x i).card : ℝ) ≤ Real.exp (2 * lmax)) := by
  constructor
  · intro i hi p hp
    exact le_trans (Pint_le_exp hp) (Real.exp_le_exp.mpr (by linarith [hl i hi]))
  · intro i hi
    exact le_trans (card_Pint_le_exp i) (Real.exp_le_exp.mpr (by linarith [hl i hi]))

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.famB_cotas
#print axioms H1Lichtman.DadosOp.Pmax_exp
