/-
# ⟨f, Tf⟩ = Pair, a identidade (9.19) e a cota (9.21) da norma de f   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3" e "pode continuar". Este arquivo: as peças da seção 9 de
  Lichtman (arXiv 2611.28392) entre o Lema 9.5 e a Proposição 9.6 — o produto interno ⟨f, Tf⟩ é o
  pareamento `Pair` da ponte (9.12); a identidade (9.19) na forma de núcleo; a cota (9.21) da norma
  de f; e (9.23) combinada com (9.21).

DEFINIÇÕES (O : DadosOp)
  fE Dd        = o vetor f de (9.8) em EuclideanSpace ℂ (estados Dd).
  PairA bom Dd = Σ_{s,s'} f(s)·G(s)·T(s,s')·G(s')·f(s'),  G = indicador de `bom`  (= ⟨f, Af⟩).
  κ            = V^{−(nA+1)}, o peso de (9.9) na versão com tuplas ordenadas.

O QUE ESTÁ PROVADO
  * `inner_fE_T`, `inner_fE_A` : ⟨f, Tf⟩ = Pair Dd  e  ⟨f, Af⟩ = PairA bom Dd.
  * `identidade_919` : Pair − PairA = Σ (1−G)(s)·f(s)T(s,s')f(s') + Σ G(s)(1−G)(s')·f(s)T(s,s')f(s')
        ((9.19)).
  * `abs_fv_le` : |f(s)| ≤ Bb, se |b| ≤ Bb  (o sup|f| de (9.21)).
  * `card_mult_le` : #{x ∈ [lo, hi] : c | x} ≤ hi/c, se lo ≥ 1.
  * `prod_wP_n`, `massa_Tup_le` : Σ_{t ∈ Tup n} 1/(V^n·∏t) = ∏_i massa(𝒫_i, w_i, n) ≤ 1, se V_i > 0.
  * `norma_f_921` : se V_i > 0, D·Y·M > 0, N ≥ 0 e |b| ≤ Bb, então
        κ·‖f‖² ≤ 16·Bb²·D·Y·M·(N+1)   ((9.21)).
  * `cota_fAf` : com as mesmas hipóteses, `HipSup`, Y > 0 e R ≥ 1,
        κ·|⟨f, Af⟩| ≤ (16·Bb²·D·Y·M·(N+1))^{1−1/(2R)} · (Bb²·17(2K+1)·κ·T_R)^{1/(2R)},
        K = ⌈512·R·18·D·Y⌉, para qualquer predicado `bom`   ((9.23) com (9.21)).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * são as condições de Lichtman (3.1), (6.1) e (9.5)–(9.7).
-/
import H13Fibras
import H13Lema93
import Mathlib.Tactic

open Finset Matrix

open scoped InnerProductSpace

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable (O : DadosOp)

/-- O vetor `f` de (9.8) no espaço euclidiano dos estados. -/
noncomputable def fE (Dd : ℝ) : EuclideanSpace ℂ (O.estados Dd) :=
  WithLp.toLp 2 (fun s : O.estados Dd => (O.fv s.1 : ℂ))

open Classical in
/-- O pareamento com `A = GTG`. -/
noncomputable def PairA (bom : O.Est → Prop) (Dd : ℝ) : ℂ :=
  ∑ s ∈ O.estados Dd, ∑ s' ∈ O.estados Dd,
    (O.fv s : ℂ) * ((if bom s then (1 : ℂ) else 0) * O.nucleo Dd s s' *
      (if bom s' then (1 : ℂ) else 0)) * (O.fv s' : ℂ)

variable {O}

/-! ## 1. Produtos internos -/

theorem inner_fE_mat (Dd : ℝ) (A : Matrix (O.estados Dd) (O.estados Dd) ℂ) :
    ⟪O.fE Dd, Matrix.toEuclideanCLM (n := O.estados Dd) (𝕜 := ℂ) A (O.fE Dd)⟫_ℂ
      = ∑ s : O.estados Dd, ∑ s' : O.estados Dd, (O.fv s.1 : ℂ) * A s s' * (O.fv s'.1 : ℂ) := by
  unfold fE
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s' _ => ?_
  ring

theorem soma_sub (Dd : ℝ) (F : O.Est → O.Est → ℂ) :
    ∑ s : O.estados Dd, ∑ s' : O.estados Dd, F s.1 s'.1
      = ∑ s ∈ O.estados Dd, ∑ s' ∈ O.estados Dd, F s s' := by
  rw [← Finset.sum_coe_sort (O.estados Dd) (fun s => ∑ s' ∈ O.estados Dd, F s s')]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Finset.sum_coe_sort (O.estados Dd) (fun s' => F s.1 s')

/-- **⟨f, Tf⟩ é o pareamento da ponte (9.12).** -/
theorem inner_fE_T (Dd : ℝ) :
    ⟪O.fE Dd, Matrix.toEuclideanCLM (n := O.estados Dd) (𝕜 := ℂ) (O.Tmat Dd) (O.fE Dd)⟫_ℂ
      = O.Pair Dd := by
  rw [inner_fE_mat]
  unfold Pair
  exact soma_sub Dd (fun s s' => (O.fv s : ℂ) * O.nucleo Dd s s' * (O.fv s' : ℂ))

open Classical in
/-- **⟨f, Af⟩ = PairA.** -/
theorem inner_fE_A (bom : O.Est → Prop) (Dd : ℝ) :
    ⟪O.fE Dd, Matrix.toEuclideanCLM (n := O.estados Dd) (𝕜 := ℂ) (O.Amat bom Dd) (O.fE Dd)⟫_ℂ
      = O.PairA bom Dd := by
  rw [inner_fE_mat]
  unfold PairA
  exact soma_sub Dd (fun s s' => (O.fv s : ℂ) * ((if bom s then (1 : ℂ) else 0) *
    O.nucleo Dd s s' * (if bom s' then (1 : ℂ) else 0)) * (O.fv s' : ℂ))

open Classical in
/-- **(9.19)** na forma de núcleo: ⟨f, Tf⟩ − ⟨f, Af⟩ = ⟨(1−G)f, Tf⟩ + ⟨Gf, T(1−G)f⟩. -/
theorem identidade_919 (bom : O.Est → Prop) (Dd : ℝ) :
    O.Pair Dd - O.PairA bom Dd
      = ∑ s ∈ O.estados Dd, ∑ s' ∈ O.estados Dd,
          (if bom s then (0 : ℂ) else 1) * ((O.fv s : ℂ) * O.nucleo Dd s s' * (O.fv s' : ℂ))
        + ∑ s ∈ O.estados Dd, ∑ s' ∈ O.estados Dd,
          (if bom s then (1 : ℂ) else 0) * (if bom s' then (0 : ℂ) else 1) *
            ((O.fv s : ℂ) * O.nucleo Dd s s' * (O.fv s' : ℂ)) := by
  unfold Pair PairA
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ => ?_
  split_ifs <;> ring

/-! ## 2. A cota (9.21) -/

theorem abs_fv_le {Bb : ℝ} (hBb : 0 ≤ Bb) (hb : ∀ n, |O.b n| ≤ Bb) (s : O.Est) :
    |O.fv s| ≤ Bb := by
  unfold fv
  split_ifs
  · rw [abs_mul]
    calc |nuZ (zz O.ζ O.x) _| * |O.b _| ≤ 1 * Bb :=
          mul_le_mul (abs_nuZ_le _ _) (hb _) (abs_nonneg _) zero_le_one
      _ = Bb := one_mul _
  · simpa using hBb

theorem card_mult_le {lo hi c : ℕ} (hlo : 1 ≤ lo) :
    ((Finset.Icc lo hi).filter (fun x => c ∣ x)).card ≤ hi / c := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div hi c]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx ⊢
  exact ⟨⟨by omega, hx.1.2⟩, hx.2⟩

theorem prod_wP_n {n : ℕ} (t : O.J → Fin n → ℕ) :
    ∏ i : O.J, ∏ l, O.wP i (t i l) = 1 / (O.V ^ n * (prodTup t : ℝ)) := by
  unfold wP V prodTup
  simp only [one_div]
  rw [← Finset.prod_pow, Nat.cast_prod, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_prod, Finset.prod_inv_distrib, mul_inv, ← Finset.prod_inv_distrib]
  rw [← Finset.prod_inv_distrib]
  have : ∏ l : Fin n, ((O.Vi i))⁻¹ = (O.Vi i ^ n)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [← this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [mul_inv, mul_comm]

/-- **A massa das tuplas é no máximo 1**: `Σ_t 1/(V^n·∏t) = ∏_i massa ≤ 1`. -/
theorem massa_Tup_le (hV : ∀ i ∈ O.J, 0 < O.Vi i) (n : ℕ) :
    ∑ t ∈ O.Tup n, 1 / (O.V ^ n * (prodTup t : ℝ)) ≤ 1 := by
  have e : ∑ t ∈ O.Tup n, 1 / (O.V ^ n * (prodTup t : ℝ))
      = ∏ i : O.J, massa (Pint O.α O.x i) (O.wP i) n := by
    rw [← soma_pi_massa (fun i : O.J => Pint O.α O.x i) (fun i : O.J => O.wP i) n]
    unfold Tup
    exact Finset.sum_congr rfl fun t _ => (prod_wP_n t).symm
  rw [e]
  refine Finset.prod_le_one₀ (fun i _ => massa_nonneg (fun p _ => wP_nonneg (hV i i.2) p) n) ?_
  intro i _
  calc massa (Pint O.α O.x i) (O.wP i) n ≤ (∑ p ∈ Pint O.α O.x i, O.wP i p) ^ n :=
        massa_le (fun p _ => wP_nonneg (hV i i.2) p) n
    _ = 1 := by rw [soma_wP (hV i i.2), one_pow]

/-- **(9.21)**: `κ·‖f‖² ≤ 16·Bb²·D·Y·M·(N+1)`. -/
theorem norma_f_921 (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hX : 0 < Dd * O.Y * O.M)
    (hN : 0 ≤ O.N) {Bb : ℝ} (hBb : 0 ≤ Bb) (hb : ∀ n, |O.b n| ≤ Bb) :
    (O.V ^ (O.nA + 1))⁻¹ * ‖O.fE Dd‖ ^ 2 ≤ 16 * Bb ^ 2 * (Dd * O.Y * O.M) * (O.N + 1) := by
  have hV0 : 0 < O.V := Finset.prod_pos fun i _ => hV i i.2
  have hκ : 0 < (O.V ^ (O.nA + 1))⁻¹ := inv_pos.mpr (pow_pos hV0 _)
  set lo := ⌈Dd * O.Y * O.M⌉₊ with hlo
  set hi := ⌊16 * Dd * O.Y * O.M⌋₊ with hhi
  set Iy := Finset.Icc ⌈O.N⌉₊ ⌊2 * O.N⌋₊ with hIy
  have hlo1 : 1 ≤ lo := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr hX))
  -- ‖f‖² ≤ Bb²·#estados
  have h1 : ‖O.fE Dd‖ ^ 2 ≤ Bb ^ 2 * (O.estados Dd).card := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ s : O.estados Dd, ‖(O.fE Dd) s‖ ^ 2 ≤ Bb ^ 2 := by
      intro s
      have e : ‖(O.fE Dd) s‖ = |O.fv s.1| := by
        unfold fE
        simp
      rw [e]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_fv_le hBb hb _) 2
    calc ∑ s, ‖(O.fE Dd) s‖ ^ 2 ≤ ∑ _s : O.estados Dd, Bb ^ 2 :=
          Finset.sum_le_sum fun s _ => hterm s
      _ = Bb ^ 2 * (O.estados Dd).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  -- #estados ≤ Σ_t #{x : ∏t | x}·#Iy
  have h2 : ((O.estados Dd).card : ℝ) ≤ ∑ t ∈ O.Tup (O.nA + 1),
      (((Finset.Icc lo hi).filter (fun x => prodTup t ∣ x)).card : ℝ) * (Iy.card : ℝ) := by
    have hmaps : ((O.estados Dd : Set O.Est)).MapsTo (fun s => s.2) (O.Tup (O.nA + 1)) := by
      intro s hs
      have hs' : s ∈ O.estados Dd := hs
      exact (mem_estados.mp hs').2.1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    refine Finset.sum_le_sum fun t _ => ?_
    have hinj : ((O.estados Dd).filter (fun s => s.2 = t)).card
        ≤ (((Finset.Icc lo hi).filter (fun x => prodTup t ∣ x)) ×ˢ Iy).card := by
      refine Finset.card_le_card_of_injOn (fun s => s.1) ?_ ?_
      · intro s hs
        have hs' : s ∈ (O.estados Dd).filter (fun s => s.2 = t) := hs
        obtain ⟨hsE, hst⟩ := Finset.mem_filter.mp hs'
        obtain ⟨⟨hx, hy, -⟩, -, hdv⟩ := mem_estados.mp hsE
        rw [hst] at hdv
        show s.1 ∈ ((Finset.Icc lo hi).filter (fun x => prodTup t ∣ x)) ×ˢ Iy
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, hdv⟩, hy⟩
      · intro s hs s' hs' h
        have h1' : s ∈ (O.estados Dd).filter (fun s => s.2 = t) := hs
        have h2' : s' ∈ (O.estados Dd).filter (fun s => s.2 = t) := hs'
        exact Prod.ext h ((Finset.mem_filter.mp h1').2.trans (Finset.mem_filter.mp h2').2.symm)
    rw [Finset.card_product] at hinj
    exact_mod_cast hinj
  -- #Iy ≤ N + 1
  have hIy1 : (Iy.card : ℝ) ≤ O.N + 1 := by
    rw [hIy, Nat.card_Icc]
    have e1 : (⌊2 * O.N⌋₊ : ℝ) ≤ 2 * O.N := Nat.floor_le (by linarith)
    have e2 : O.N ≤ (⌈O.N⌉₊ : ℝ) := Nat.le_ceil _
    rcases le_or_gt ⌈O.N⌉₊ (⌊2 * O.N⌋₊ + 1) with h | h
    · rw [Nat.cast_sub h]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le h.le]; push_cast; linarith
  -- #{x : c | x} ≤ 16DYM/c
  have hx1 : ∀ t ∈ O.Tup (O.nA + 1),
      (((Finset.Icc lo hi).filter (fun x => prodTup t ∣ x)).card : ℝ)
        ≤ 16 * (Dd * O.Y * O.M) / (prodTup t : ℝ) := by
    intro t ht
    have hc0 : (0 : ℝ) < prodTup t := by exact_mod_cast prodTup_pos ht
    calc (((Finset.Icc lo hi).filter (fun x => prodTup t ∣ x)).card : ℝ)
        ≤ ((hi / prodTup t : ℕ) : ℝ) := by exact_mod_cast card_mult_le hlo1
      _ ≤ (hi : ℝ) / prodTup t := Nat.cast_div_le
      _ ≤ 16 * (Dd * O.Y * O.M) / (prodTup t : ℝ) := by
          apply div_le_div_of_nonneg_right _ hc0.le
          have : (hi : ℝ) ≤ 16 * Dd * O.Y * O.M := Nat.floor_le (by nlinarith)
          linarith
  -- juntando
  have hsum : ∑ t ∈ O.Tup (O.nA + 1),
      (((Finset.Icc lo hi).filter (fun x => prodTup t ∣ x)).card : ℝ) * (Iy.card : ℝ)
        ≤ 16 * (Dd * O.Y * O.M) * (O.N + 1) * ∑ t ∈ O.Tup (O.nA + 1), 1 / (prodTup t : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have hc0 : (0 : ℝ) < prodTup t := by exact_mod_cast prodTup_pos ht
    have hN1 : (0 : ℝ) ≤ O.N + 1 := by linarith
    calc (((Finset.Icc lo hi).filter (fun x => prodTup t ∣ x)).card : ℝ) * (Iy.card : ℝ)
        ≤ 16 * (Dd * O.Y * O.M) / (prodTup t : ℝ) * (O.N + 1) :=
          mul_le_mul (hx1 t ht) hIy1 (Nat.cast_nonneg _) (by positivity)
      _ = 16 * (Dd * O.Y * O.M) * (O.N + 1) * (1 / (prodTup t : ℝ)) := by ring
  have hmassa := massa_Tup_le hV (O.nA + 1)
  have hκsum : (O.V ^ (O.nA + 1))⁻¹ * ∑ t ∈ O.Tup (O.nA + 1), 1 / (prodTup t : ℝ)
      = ∑ t ∈ O.Tup (O.nA + 1), 1 / (O.V ^ (O.nA + 1) * (prodTup t : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [one_div, one_div, mul_inv]
  have hBb2 : 0 ≤ Bb ^ 2 := sq_nonneg _
  have hP : 0 ≤ 16 * (Dd * O.Y * O.M) * (O.N + 1) := by
    have : 0 ≤ O.N + 1 := by linarith
    positivity
  calc (O.V ^ (O.nA + 1))⁻¹ * ‖O.fE Dd‖ ^ 2
      ≤ (O.V ^ (O.nA + 1))⁻¹ * (Bb ^ 2 * (O.estados Dd).card) :=
        mul_le_mul_of_nonneg_left h1 hκ.le
    _ ≤ (O.V ^ (O.nA + 1))⁻¹ * (Bb ^ 2 * (16 * (Dd * O.Y * O.M) * (O.N + 1) *
          ∑ t ∈ O.Tup (O.nA + 1), 1 / (prodTup t : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hBb2) hκ.le
        exact h2.trans hsum
    _ = Bb ^ 2 * (16 * (Dd * O.Y * O.M) * (O.N + 1)) *
          ((O.V ^ (O.nA + 1))⁻¹ * ∑ t ∈ O.Tup (O.nA + 1), 1 / (prodTup t : ℝ)) := by ring
    _ ≤ Bb ^ 2 * (16 * (Dd * O.Y * O.M) * (O.N + 1)) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hBb2 hP)
        rw [hκsum]; exact hmassa
    _ = 16 * Bb ^ 2 * (Dd * O.Y * O.M) * (O.N + 1) := by ring

/-! ## 3. (9.23) com (9.21) -/

/-- **(9.23) com (9.21)**, na normalização com peso κ = V^{−(nA+1)}. -/
theorem cota_fAf (HS : O.HipSup) (bom : O.Est → Prop) {Dd : ℝ} (hY : 0 < O.Y)
    (hX : 0 < Dd * O.Y * O.M) (hN : 0 ≤ O.N) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Bb : ℝ}
    (hBb : 0 ≤ Bb) (hb : ∀ n, |O.b n| ≤ Bb) {R : ℕ} (hR : 1 ≤ R) :
    (O.V ^ (O.nA + 1))⁻¹ *
        ‖⟪O.fE Dd, Matrix.toEuclideanCLM (n := O.estados Dd) (𝕜 := ℂ) (O.Amat bom Dd)
          (O.fE Dd)⟫_ℂ‖
      ≤ (16 * Bb ^ 2 * (Dd * O.Y * O.M) * (O.N + 1)) ^ (1 - 1 / (2 * (R : ℝ))) *
        (Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * Dd * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
          ((O.V ^ (O.nA + 1))⁻¹ * TRsoma (O.piV Dd) (O.Amat bom Dd) R)) ^ (1 / (2 * (R : ℝ))) := by
  have hV0 : 0 < O.V := Finset.prod_pos fun i _ => hV i i.2
  have hκ : 0 < (O.V ^ (O.nA + 1))⁻¹ := inv_pos.mpr (pow_pos hV0 _)
  have h95 : ‖⟪O.fE Dd, Matrix.toEuclideanCLM (n := O.estados Dd) (𝕜 := ℂ) (O.Amat bom Dd)
        (O.fE Dd)⟫_ℂ‖
      ≤ ‖O.fE Dd‖ ^ (2 - 1 / (R : ℝ)) *
        (Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * Dd * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
          TRsoma (O.piV Dd) (O.Amat bom Dd) R) ^ (1 / (2 * (R : ℝ))) :=
    lema95_f HS bom Dd hY hX hBb hb hR
  have h921 := norma_f_921 hV hX hN hBb hb (Dd := Dd)
  have hT0 : 0 ≤ TRsoma (O.piV Dd) (O.Amat bom Dd) R :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC0 : (0 : ℝ) ≤ (((2 * ⌈512 * (R : ℝ) * (18 * Dd * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have ha0 : 0 ≤ ‖O.fE Dd‖ := norm_nonneg _
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have he0 : (0 : ℝ) ≤ 1 / (2 * (R : ℝ)) := by positivity
  have he1 : 1 / (2 * (R : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hB0 : 0 ≤ Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * Dd * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
      TRsoma (O.piV Dd) (O.Amat bom Dd) R := by positivity
  have hexp : ‖O.fE Dd‖ ^ (2 - 1 / (R : ℝ))
      = (‖O.fE Dd‖ ^ 2) ^ (1 - 1 / (2 * (R : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]
    congr 1
    push_cast
    field_simp
  have hκsplit : (O.V ^ (O.nA + 1))⁻¹
      = ((O.V ^ (O.nA + 1))⁻¹) ^ (1 - 1 / (2 * (R : ℝ))) *
        ((O.V ^ (O.nA + 1))⁻¹) ^ (1 / (2 * (R : ℝ))) := by
    rw [← Real.rpow_add hκ]; simp
  calc (O.V ^ (O.nA + 1))⁻¹ *
        ‖⟪O.fE Dd, Matrix.toEuclideanCLM (n := O.estados Dd) (𝕜 := ℂ) (O.Amat bom Dd)
          (O.fE Dd)⟫_ℂ‖
      ≤ (O.V ^ (O.nA + 1))⁻¹ * (‖O.fE Dd‖ ^ (2 - 1 / (R : ℝ)) *
        (Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * Dd * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
          TRsoma (O.piV Dd) (O.Amat bom Dd) R) ^ (1 / (2 * (R : ℝ)))) :=
        mul_le_mul_of_nonneg_left h95 hκ.le
    _ = ((O.V ^ (O.nA + 1))⁻¹ * ‖O.fE Dd‖ ^ 2) ^ (1 - 1 / (2 * (R : ℝ))) *
        (Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * Dd * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
          ((O.V ^ (O.nA + 1))⁻¹ * TRsoma (O.piV Dd) (O.Amat bom Dd) R)) ^ (1 / (2 * (R : ℝ))) := by
        rw [Real.mul_rpow hκ.le (sq_nonneg _), hexp]
        rw [show Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * Dd * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
            ((O.V ^ (O.nA + 1))⁻¹ * TRsoma (O.piV Dd) (O.Amat bom Dd) R)
            = (O.V ^ (O.nA + 1))⁻¹ * (Bb ^ 2 *
              (((2 * ⌈512 * (R : ℝ) * (18 * Dd * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
              TRsoma (O.piV Dd) (O.Amat bom Dd) R) by ring]
        rw [Real.mul_rpow hκ.le hB0]
        conv_lhs => rw [hκsplit]
        ring
    _ ≤ (16 * Bb ^ 2 * (Dd * O.Y * O.M) * (O.N + 1)) ^ (1 - 1 / (2 * (R : ℝ))) *
        (Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * Dd * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
          ((O.V ^ (O.nA + 1))⁻¹ * TRsoma (O.piV Dd) (O.Amat bom Dd) R)) ^ (1 / (2 * (R : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
        exact Real.rpow_le_rpow (by positivity) h921 (by linarith)

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.inner_fE_T
#print axioms H1Lichtman.DadosOp.inner_fE_A
#print axioms H1Lichtman.DadosOp.identidade_919
#print axioms H1Lichtman.DadosOp.norma_f_921
#print axioms H1Lichtman.DadosOp.cota_fAf
