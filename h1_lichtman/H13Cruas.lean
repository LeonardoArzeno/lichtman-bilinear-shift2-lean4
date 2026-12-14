/-
# As cotas cruas da aresta média: linha, coluna e Schur   (13–14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3" / "continue até terminar". Prova as hipóteses hKc e hAr de
  `momento_medio_le` (H13Instancia): as contagens cruas das arestas, Lichtman (11.8) e (11.17).

DEFINIÇÕES
  fcB P p    = 1 se p está pendente em P, senão 1/(p+1)   (cota de |fatorChega| com o peso médio).
  caixaV D   = [⌈DYM⌉, ⌊16DYM⌋] × [⌈N⌉, ⌊2N⌋]   (a caixa dos vetores).
  H_s        = 1 + #[−⌈9Y⌉, ⌈9Y⌉]·16L^{3A₀}/Y,   k = #J.
  Rcru B     = 2^k·16·H_s·∏_i(1 + B/V_i)   (linha);   Ccru B = 2^k·16·H_s·(1+B)^k·∏_i(1 + 1/V_i)   (coluna).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `card_alvos_det` : com v primitivo, x(v) ≥ X e alvos com x' ∈ [lo, lo+15X], no máximo 16 alvos têm
    det(v, ·) prescrito.  `soma_alvos_Hmin`, `soma_fontes_Hmin` : Σ_{alvos (fontes)} |H^min| ≤ 16·Σ_k |H^min(k)|.
  * `norm_transM_le` : ‖transM bwMedio‖ ≤ (nA+1)^{−k}·∏_i fcB/V_i·|H^min| nas transições admissíveis.
  * `linha_transM` : Σ_{s', c} ‖transM‖·∏_{a∈A}[vAr a = q a] ≤ 2^k·16H_s·Δ^{|A|}·∏_i(1 + B/V_i)
    (A = endereços de uma mesma aresta; ν ≤ Δ nos primos).
  * `razao_medida` : m(s)·∏ν(a)·∏_{S}ν(b) = m(s')·∏ν(b)·∏_{I}ν(a)  (a = primos que chegam, b = primos que
    saem, S = intervalos guardados, I = intervalos cujo primo que chega estava pendente).
  * `decomp_fonte` : a memória da fonte é determinada pela memória do alvo, pelos primos que saem, pelo
    vetor da fonte e por I.
  * `coluna_pontual`, `coluna_transM` : Σ_{s, c} ‖transM‖·m(s)/m(s') ≤ Ccru B.
  * `linha_prescrita` : a hipótese hAr de `momento_medio_le`, com Rr = Rcru B.
  * `norma_crua` : para |χ| ≤ 1, ‖E·χ u‖²_m ≤ Rcru B·Ccru B·‖u‖²_m — a hipótese hKc, com ρc² = Rcru·Ccru.
  * `nuP_le_one` : ν ≤ 1 nos primos dos intervalos (Δ = 1 é admissível).

HIPÓTESES (não provadas aqui)
  * `Hip` (dados de §6), `HipSup` (intervalos disjuntos, J ≠ ∅), V_i > 0, A₀ > 0, D > 0, DYM > 0.
  * Δ ≥ ν nos primos (em `linha_transM`, `linha_prescrita`).

DE ONDE VÊM AS HIPÓTESES
  * Hip, HipSup: Lichtman (3.1), (6.1) e §11.  A soma de |H^min| (`soma_Hmin_le`): H13 anteriores.
-/
import H13Instancia
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Alvos com determinante prescrito -/

/-- Se `det(v, v') = det(v, v'')` com `v` primitivo, então `x(v) | x(v'') − x(v')`. -/
theorem dvd_dif_x {v v' v'' : ℕ × ℕ} (hcop : Nat.Coprime v.1 v.2)
    (h : detN v v' = detN v v'') : (v.1 : ℤ) ∣ (v''.1 : ℤ) - v'.1 := by
  unfold detN at h
  have h2 : (v.1 : ℤ) * ((v''.2 : ℤ) - v'.2) = (v.2 : ℤ) * ((v''.1 : ℤ) - v'.1) := by linarith
  have hcop' : IsCoprime (v.1 : ℤ) (v.2 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  exact hcop'.dvd_of_dvd_mul_left ⟨_, h2.symm⟩

/-- Para `v` primitivo com `x(v) ≥ X` e alvos com `x' ∈ [lo, lo + 15X]`, há no máximo 16 alvos com
determinante prescrito. -/
theorem card_alvos_det {v : ℕ × ℕ} (hcop : Nat.Coprime v.1 v.2) {X : ℕ} (hX : 1 ≤ X)
    (hx : X ≤ v.1) (S : Finset (ℕ × ℕ)) (lo : ℕ) (hS : ∀ w ∈ S, lo ≤ w.1 ∧ w.1 ≤ lo + 15 * X)
    (j : ℤ) : (S.filter (fun w => detN v w = j)).card ≤ 16 := by
  set T := S.filter (fun w => detN v w = j) with hT
  by_cases hne : T.Nonempty
  · obtain ⟨w0, hw0⟩ := hne
    have hw0' := Finset.mem_filter.mp hw0
    -- injeção w ↦ (x(w) − lo)/x(v)
    have hx0 : 0 < v.1 := by omega
    have hinj : Set.InjOn (fun w : ℕ × ℕ => (w.1 - lo) / v.1) (T : Set (ℕ × ℕ)) := by
      intro w hw w' hw' hww
      rw [Finset.mem_coe, Finset.mem_filter] at hw hw'
      have hd := dvd_dif_x hcop (hw.2.trans hw'.2.symm)
      have hb := hS w hw.1
      have hb' := hS w' hw'.1
      -- mesmas classes mod x e mesmo quociente ⟹ mesmo x
      have hx_eq : w.1 = w'.1 := by
        obtain ⟨m, hm⟩ := hd
        have e1 : ((w.1 - lo) / v.1 : ℕ) = ((w'.1 - lo) / v.1 : ℕ) := hww
        have e2 : ((w'.1 : ℤ) - w.1) = v.1 * m := hm
        -- |m| < 1
        have hq1 := Nat.div_add_mod (w.1 - lo) v.1
        have hq2 := Nat.div_add_mod (w'.1 - lo) v.1
        have hr1 := Nat.mod_lt (w.1 - lo) hx0
        have hr2 := Nat.mod_lt (w'.1 - lo) hx0
        rw [e1] at hq1
        have : (((w'.1 - lo : ℕ) : ℤ) - ((w.1 - lo : ℕ) : ℤ)) =
            (((w'.1 - lo) % v.1 : ℕ) : ℤ) - (((w.1 - lo) % v.1 : ℕ) : ℤ) := by
          have h1 : ((w.1 - lo : ℕ) : ℤ) = (v.1 : ℤ) * (((w'.1 - lo) / v.1 : ℕ) : ℤ) +
              (((w.1 - lo) % v.1 : ℕ) : ℤ) := by exact_mod_cast hq1.symm
          have h2 : ((w'.1 - lo : ℕ) : ℤ) = (v.1 : ℤ) * (((w'.1 - lo) / v.1 : ℕ) : ℤ) +
              (((w'.1 - lo) % v.1 : ℕ) : ℤ) := by exact_mod_cast hq2.symm
          linarith
        have h3 : ((w'.1 - lo : ℕ) : ℤ) - ((w.1 - lo : ℕ) : ℤ) = (w'.1 : ℤ) - w.1 := by
          push_cast [Nat.cast_sub hb.1, Nat.cast_sub hb'.1]; ring
        rw [h3, e2] at this
        have h4 : |(v.1 : ℤ) * m| < v.1 := by
          rw [this]
          rw [abs_lt]
          constructor <;> push_cast <;> omega
        rw [abs_mul] at h4
        have h5 : |m| < 1 := by
          have hv : (0 : ℤ) < v.1 := by exact_mod_cast hx0
          rw [abs_of_pos hv] at h4
          nlinarith [abs_nonneg m]
        have hm0 : m = 0 := by
          have := abs_lt.mp h5; omega
        rw [hm0, mul_zero] at e2
        omega
      -- determinante e x determinam y
      have hy_eq : w.2 = w'.2 := by
        have := hw.2.trans hw'.2.symm
        unfold detN at this
        rw [hx_eq] at this
        have hv : (v.1 : ℤ) ≠ 0 := by exact_mod_cast hx0.ne'
        have : (v.1 : ℤ) * w.2 = (v.1 : ℤ) * w'.2 := by linarith
        have := mul_left_cancel₀ hv this
        exact_mod_cast this
      exact Prod.ext hx_eq hy_eq
    calc T.card = (T.image (fun w : ℕ × ℕ => (w.1 - lo) / v.1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range 16).card := by
          apply Finset.card_le_card
          intro q hq
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
          have hb := hS w (Finset.mem_filter.mp hw).1
          rw [Finset.mem_range]
          have : (w.1 - lo) / v.1 ≤ (15 * X) / v.1 := Nat.div_le_div_right (by omega)
          have h15 : (15 * X) / v.1 ≤ 15 := by
            rw [Nat.div_le_iff_le_mul_add_pred hx0]
            nlinarith
          omega
      _ = 16 := Finset.card_range 16
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp


/-! ## 2. A soma de `|H^min|` sobre os alvos -/

/-- `Σ_{w ∈ S} [d | det(v, w)]·‖H^min(det/d)‖ ≤ 16·Σ_{|k| ≤ ⌈9Y⌉} ‖H^min(k)‖`. -/
theorem soma_alvos_Hmin {L A₀ Y : ℝ} (hY : 0 < Y) {v : ℕ × ℕ} (hcop : Nat.Coprime v.1 v.2)
    {X : ℕ} (hX : 1 ≤ X) (hx : X ≤ v.1) (S : Finset (ℕ × ℕ)) (lo : ℕ)
    (hS : ∀ w ∈ S, lo ≤ w.1 ∧ w.1 ≤ lo + 15 * X) (d : ℕ) (hd : 0 < d) (a b : ℤ) :
    ∑ w ∈ S, (if (d : ℤ) ∣ detN v w then ‖Hmin L A₀ Y (detN v w / d) a b‖ else 0)
      ≤ 16 * ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, ‖Hmin L A₀ Y k a b‖ := by
  classical
  set Ks := Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉ with hKs
  -- só os k com Hmin ≠ 0 contam, e esses estão em Ks
  have hsupp : ∀ w ∈ S, (if (d : ℤ) ∣ detN v w then ‖Hmin L A₀ Y (detN v w / d) a b‖ else 0)
      = if (d : ℤ) ∣ detN v w ∧ detN v w / d ∈ Ks then ‖Hmin L A₀ Y (detN v w / d) a b‖ else 0 := by
    intro w _
    by_cases h1 : (d : ℤ) ∣ detN v w
    · by_cases h2 : detN v w / d ∈ Ks
      · simp [h1, h2]
      · simp only [h1, true_and, h2, ↓reduceIte, and_false]
        by_contra hne
        have hne' : Hmin L A₀ Y (detN v w / d) a b ≠ 0 := by
          intro h0; apply hne; simp [h0]
        have habs := DadosOp.abs_lt_de_Hmin hY hne'
        apply h2
        rw [hKs, Finset.mem_Icc]
        rw [abs_lt] at habs
        constructor
        · have : -(⌈9 * Y⌉ : ℝ) ≤ ((detN v w / d : ℤ) : ℝ) := by
            have := Int.le_ceil (9 * Y); linarith
          exact_mod_cast this
        · have : ((detN v w / d : ℤ) : ℝ) ≤ (⌈9 * Y⌉ : ℝ) := by
            have := Int.le_ceil (9 * Y); linarith
          exact_mod_cast this
    · simp [h1]
  rw [Finset.sum_congr rfl hsupp, ← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => detN v w / d) (t := Ks)
    (fun w hw => (Finset.mem_filter.mp hw).2.2)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  calc ∑ w ∈ (S.filter (fun w => (d : ℤ) ∣ detN v w ∧ detN v w / d ∈ Ks)).filter
          (fun w => detN v w / d = k), ‖Hmin L A₀ Y (detN v w / d) a b‖
      = ∑ w ∈ (S.filter (fun w => (d : ℤ) ∣ detN v w ∧ detN v w / d ∈ Ks)).filter
          (fun w => detN v w / d = k), ‖Hmin L A₀ Y k a b‖ := by
        refine Finset.sum_congr rfl (fun w hw => ?_)
        rw [(Finset.mem_filter.mp hw).2]
    _ = (((S.filter (fun w => (d : ℤ) ∣ detN v w ∧ detN v w / d ∈ Ks)).filter
          (fun w => detN v w / d = k)).card : ℝ) * ‖Hmin L A₀ Y k a b‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 16 * ‖Hmin L A₀ Y k a b‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hsub : (S.filter (fun w => (d : ℤ) ∣ detN v w ∧ detN v w / d ∈ Ks)).filter
            (fun w => detN v w / d = k) ⊆ S.filter (fun w => detN v w = d * k) := by
          intro w hw
          obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
          obtain ⟨hwS, hdv, _⟩ := Finset.mem_filter.mp hw1
          refine Finset.mem_filter.mpr ⟨hwS, ?_⟩
          rw [← hw2]
          exact (Int.mul_ediv_cancel' hdv).symm
        have := (Finset.card_le_card hsub).trans (card_alvos_det hcop hX hx S lo hS ((d : ℤ) * k))
        exact_mod_cast this


/-! ## 3. Soma sobre as escolhas de primos com valores prescritos -/

open Classical in
/-- **Prescrições**: Σ_{a ∈ ∏ T_i} ∏_i h_i(a_i)·∏_{i∈I}[a i = Q i] ≤ Δ^{|I|}·∏_i c_i, se Σ_{T_i} h_i ≤ c_i,
1 ≤ c_i e h_i ≤ Δ nos pontos de T_i. -/
theorem soma_prescrita {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → Finset ℕ)
    (h : ι → ℕ → ℝ) (hh : ∀ i p, 0 ≤ h i p) (c : ι → ℝ) (hc1 : ∀ i, 1 ≤ c i)
    (hc : ∀ i, ∑ p ∈ T i, h i p ≤ c i) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (I : Finset ι)
    (hΔ : ∀ i ∈ I, ∀ p ∈ T i, h i p ≤ Δ) (Q : ι → ℕ) :
    ∑ a ∈ Fintype.piFinset T, (∏ i, h i (a i)) * ∏ i ∈ I, (if a i = Q i then (1 : ℝ) else 0)
      ≤ Δ ^ I.card * ∏ i, c i := by
  have e1 : ∀ a : ι → ℕ, (∏ i, h i (a i)) * ∏ i ∈ I, (if a i = Q i then (1 : ℝ) else 0)
      = ∏ i, (h i (a i) * (if i ∈ I then (if a i = Q i then (1 : ℝ) else 0) else 1)) := by
    intro a
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ I)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i => i ∉ I),
        (if i ∈ I then (if a i = Q i then (1 : ℝ) else 0) else 1) = 1 :=
      Finset.prod_eq_one (fun i hi => by rw [if_neg (Finset.mem_filter.mp hi).2])
    rw [h1, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [if_pos hi]
  simp_rw [e1]
  rw [← Finset.prod_univ_sum (t := T)
    (f := fun i p => h i p * (if i ∈ I then (if p = Q i then (1 : ℝ) else 0) else 1))]
  calc ∏ i, ∑ p ∈ T i, h i p * (if i ∈ I then (if p = Q i then (1 : ℝ) else 0) else 1)
      ≤ ∏ i, (if i ∈ I then Δ else c i) := by
        apply Finset.prod_le_prod₀
        · intro i _
          apply Finset.sum_nonneg
          intro p _
          apply mul_nonneg (hh i p)
          split_ifs <;> norm_num
        · intro i _
          by_cases hi : i ∈ I
          · simp only [hi, ↓reduceIte, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_ite_eq']
            split_ifs with hq
            · exact hΔ i hi (Q i) hq
            · exact hΔ0
          · simp only [hi, ↓reduceIte, mul_one]
            exact hc i
    _ = Δ ^ I.card * ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), c i := by
        rw [Finset.prod_ite, Finset.prod_const]
        congr 2
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ Δ ^ I.card * ∏ i, c i := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hΔ0 _)
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∉ I)]
        have h0 : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), c i :=
          Finset.prod_nonneg (fun i _ => le_trans zero_le_one (hc1 i))
        have h2 : 1 ≤ ∏ i ∈ Finset.univ.filter (fun i => ¬ i ∉ I), c i :=
          (le_of_eq Finset.prod_const_one.symm).trans
            (Finset.prod_le_prod₀ (fun i _ => zero_le_one) (fun i _ => hc1 i))
        nlinarith


namespace DadosOp

variable {O : DadosOp}

/-! ## 4. A cota pontual da transição -/

open Classical in
/-- O fator cru de um primo que chega (1 se pendente, 1/(p+1) se nasce). -/
noncomputable def fcB (P : Finset (ℕ × ℕ)) (p : ℕ) : ℝ :=
  if ∃ ℓ, (p, ℓ) ∈ P then 1 else 1 / ((p : ℝ) + 1)

theorem fcB_nonneg (P : Finset (ℕ × ℕ)) (p : ℕ) : 0 ≤ fcB P p := by
  unfold fcB; split_ifs <;> positivity

theorem abs_fatorChega_le (P : Finset (ℕ × ℕ)) (p : ℕ) (v' : ℕ × ℕ) :
    |fatorChega bwMedio P p v'| ≤ fcB P p := by
  unfold fatorChega fcB bwMedio
  split_ifs
  · simp
  · simp
  · rw [abs_of_nonneg (by positivity)]

theorem um_div_V (hV : ∀ i ∈ O.J, 0 < O.Vi i) : 1 / O.V = ∏ i : O.J, 1 / O.Vi i := by
  unfold V
  rw [one_div, ← Finset.prod_inv_distrib]
  simp only [one_div]

open Classical in
/-- **Cota pontual** de `transM` com o peso médio. -/
theorem norm_transM_le {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) (σ : O.EstM) (c : O.Escolha)
    (σ' : O.EstM) :
    ‖O.transM bwMedio Dd σ c σ'‖ ≤
      if compat c.1 σ.2.1 σ'.2.1 ∧ (prodTup (dPos σ.2.1 c.1) : ℤ) ∣ detN σ.1 σ'.1 ∧
          σ'.2.2 = O.memNova σ.2.2 c σ.1 σ.2.1 σ'.2.1 then
        (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
          (∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i)) / O.Vi i) *
          ‖Hmin O.L O.A₀ O.Y (detN σ.1 σ'.1 / (prodTup (dPos σ.2.1 c.1) : ℤ))
            (aProd (bPos σ'.2.1 c.1)) (aProd (bPos σ.2.1 c.1))‖
      else 0 := by
  unfold transM
  by_cases h1 : compat c.1 σ.2.1 σ'.2.1 ∧ Dd ≤ (prodTup (dPos σ.2.1 c.1) : ℝ) ∧
      (prodTup (dPos σ.2.1 c.1) : ℝ) < 2 * Dd ∧
      (prodTup (dPos σ.2.1 c.1) : ℤ) ∣ detN σ.1 σ'.1 ∧
      σ'.2.2 = O.memNova σ.2.2 c σ.1 σ.2.1 σ'.2.1 ∧
      O.bomL (σ.1, σ.2.1) ∧ O.bomL (σ'.1, σ'.2.1)
  · rw [if_pos h1]
    obtain ⟨hc, hDd, _, hdv, hmem, _, _⟩ := h1
    rw [if_pos ⟨hc, hdv, hmem⟩]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hd0 : (0 : ℝ) < prodTup (dPos σ.2.1 c.1) := lt_of_lt_of_le hD hDd
    have hVpos : 0 < O.V := Finset.prod_pos (fun i _ => hV i i.2)
    have hp0 : 0 ≤ O.pesoT Dd c.1 (σ.1, σ.2.1) (σ'.1, σ'.2.1) := by
      unfold pesoT
      have := H.hη0 (aProd (bPos σ'.2.1 c.1) / O.Y)
      have := H.hη0 (aProd (bPos σ.2.1 c.1) / O.Y)
      positivity
    have hp1 : O.pesoT Dd c.1 (σ.1, σ.2.1) (σ'.1, σ'.2.1) ≤ 1 / O.V := by
      unfold pesoT
      have e1 := H.hη1 (aProd (bPos σ'.2.1 c.1) / O.Y)
      have e2 := H.hη1 (aProd (bPos σ.2.1 c.1) / O.Y)
      have e3 := H.hη0 (aProd (bPos σ'.2.1 c.1) / O.Y)
      have e4 := H.hη0 (aProd (bPos σ.2.1 c.1) / O.Y)
      have hq : Dd / (prodTup (dPos σ.2.1 c.1) : ℝ) / O.V ≤ 1 / O.V := by
        apply div_le_div_of_nonneg_right _ hVpos.le
        rw [div_le_one hd0]; exact hDd
      have hq0 : 0 ≤ Dd / (prodTup (dPos σ.2.1 c.1) : ℝ) / O.V := by positivity
      calc Dd / (prodTup (dPos σ.2.1 c.1) : ℝ) / O.V * O.η (aProd (bPos σ'.2.1 c.1) / O.Y) *
            O.η (aProd (bPos σ.2.1 c.1) / O.Y)
          ≤ Dd / (prodTup (dPos σ.2.1 c.1) : ℝ) / O.V * 1 * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left e1 hq0) e2 e4 (by positivity)
        _ ≤ 1 / O.V := by linarith
    have hprod : |∏ i : O.J, fatorChega bwMedio σ.2.2 (σ'.2.1 i (c.1 i)) σ'.1|
        ≤ ∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i)) := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
        (fun i _ => abs_fatorChega_le _ _ _)
    have hk : (0 : ℝ) < 1 / ((O.nA + 1 : ℝ) ^ O.J.card) := by positivity
    rw [abs_mul, abs_mul, abs_of_pos hk, abs_of_nonneg hp0]
    have hf0 : 0 ≤ ∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i)) :=
      Finset.prod_nonneg (fun i _ => fcB_nonneg _ _)
    have e5 : (1 / O.V) * ∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i))
        = ∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i)) / O.Vi i := by
      rw [um_div_V hV, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      ring
    calc 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.pesoT Dd c.1 (σ.1, σ.2.1) (σ'.1, σ'.2.1) *
          |∏ i : O.J, fatorChega bwMedio σ.2.2 (σ'.2.1 i (c.1 i)) σ'.1|
        ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (1 / O.V) *
            ∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hp1 hk.le) hprod (abs_nonneg _)
          have := hVpos; positivity
      _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
            ∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i)) / O.Vi i := by
          rw [mul_assoc, e5]
  · rw [if_neg h1, norm_zero]
    split_ifs
    · have h0 : 0 ≤ ∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i)) / O.Vi i :=
        Finset.prod_nonneg (fun i _ => div_nonneg (fcB_nonneg _ _) (hV i i.2).le)
      have : (0 : ℝ) ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) := by positivity
      exact mul_nonneg (mul_nonneg this h0) (norm_nonneg _)
    · exact le_rfl


/-! ## 5. A soma nos primos que chegam -/

open Classical in
/-- Primos pendentes num intervalo: no máximo `#P`. -/
theorem card_pendentes_le (P : Finset (ℕ × ℕ)) (T : Finset ℕ) :
    (T.filter (fun p => ∃ ℓ, (p, ℓ) ∈ P)).card ≤ P.card := by
  calc (T.filter (fun p => ∃ ℓ, (p, ℓ) ∈ P)).card ≤ (P.image Prod.fst).card := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨ℓ, hℓ⟩ := (Finset.mem_filter.mp hp).2
        exact Finset.mem_image.mpr ⟨(p, ℓ), hℓ, rfl⟩
    _ ≤ P.card := Finset.card_image_le

open Classical in
/-- `Σ_{p ∈ 𝒫_i} fcB(p)/V_i ≤ 1 + #P/V_i`. -/
theorem soma_fcB_le (hV : ∀ i ∈ O.J, 0 < O.Vi i) {i : ℕ} (hi : i ∈ O.J) (P : Finset (ℕ × ℕ)) :
    ∑ p ∈ Pint O.α O.x i, fcB P p / O.Vi i ≤ 1 + (P.card : ℝ) / O.Vi i := by
  have hV0 := hV i hi
  have hp1 : ∀ p ∈ Pint O.α O.x i, (1 : ℝ) ≤ p := by
    intro p hp
    exact_mod_cast (prime_of_mem_Pint hp).one_lt.le
  have h1 : ∀ p ∈ Pint O.α O.x i, fcB P p / O.Vi i ≤
      (if ∃ ℓ, (p, ℓ) ∈ P then (1 : ℝ) else 0) / O.Vi i + O.wP i p := by
    intro p hp
    unfold fcB wP
    have := hp1 p hp
    split_ifs
    · have : 0 ≤ 1 / ((p : ℝ) * O.Vi i) := by positivity
      linarith
    · rw [zero_div, zero_add]
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
  calc ∑ p ∈ Pint O.α O.x i, fcB P p / O.Vi i
      ≤ ∑ p ∈ Pint O.α O.x i, ((if ∃ ℓ, (p, ℓ) ∈ P then (1 : ℝ) else 0) / O.Vi i + O.wP i p) :=
        Finset.sum_le_sum h1
    _ = ((Pint O.α O.x i).filter (fun p => ∃ ℓ, (p, ℓ) ∈ P)).card / O.Vi i + 1 := by
        rw [Finset.sum_add_distrib, soma_wP hV0, ← Finset.sum_div, Finset.sum_boole]
    _ ≤ (P.card : ℝ) / O.Vi i + 1 := by
        have := card_pendentes_le P (Pint O.α O.x i)
        have h2 : (((Pint O.α O.x i).filter (fun p => ∃ ℓ, (p, ℓ) ∈ P)).card : ℝ) ≤ P.card := by
          exact_mod_cast this
        have := div_le_div_of_nonneg_right h2 hV0.le
        linarith
    _ = 1 + (P.card : ℝ) / O.Vi i := by ring

open Classical in
/-- **A soma nos primos que chegam**, com prescrições nos intervalos de `I`. -/
theorem soma_a_prescrita (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) (P : Finset (ℕ × ℕ))
    {B : ℕ} (hP : P.card ≤ B) (I : Finset O.J) (Q : O.J → ℕ) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.nuP p ≤ Δ) :
    ∑ a ∈ Afam O.α O.x O.J,
      (∏ i : O.J, (fcB P (a i) / O.Vi i * (if i ∈ I then (if ∃ ℓ, (a i, ℓ) ∈ P then 0 else 1) else 1)))
        * ∏ i ∈ I, (if a i = Q i then (1 : ℝ) else 0)
      ≤ Δ ^ I.card * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i) := by
  have hdisj : ∀ i ∈ O.J, ∀ i' ∈ O.J, i ≠ i' → Disjoint (Pint O.α O.x i) (Pint O.α O.x i') :=
    fun i hi i' hi' h => Pint_disjoint HS.hx (HS.hJ1 i hi) (HS.hJ1 i' hi') h
  apply soma_prescrita (fun i : O.J => Pint O.α O.x i)
    (fun i p => fcB P p / O.Vi i * (if i ∈ I then (if ∃ ℓ, (p, ℓ) ∈ P then 0 else 1) else 1))
  · intro i p
    have := hV i i.2
    apply mul_nonneg (div_nonneg (fcB_nonneg _ _) this.le)
    split_ifs <;> norm_num
  · intro i
    have := hV i i.2
    have : 0 ≤ (B : ℝ) / O.Vi i := by positivity
    linarith
  · intro i
    have hV0 := hV i i.2
    calc ∑ p ∈ Pint O.α O.x i, fcB P p / O.Vi i *
          (if i ∈ I then (if ∃ ℓ, (p, ℓ) ∈ P then 0 else 1) else 1)
        ≤ ∑ p ∈ Pint O.α O.x i, fcB P p / O.Vi i := by
          refine Finset.sum_le_sum (fun p _ => ?_)
          have h0 : 0 ≤ fcB P p / O.Vi i := div_nonneg (fcB_nonneg _ _) hV0.le
          split_ifs <;> nlinarith
      _ ≤ 1 + (P.card : ℝ) / O.Vi i := soma_fcB_le hV i.2 P
      _ ≤ 1 + (B : ℝ) / O.Vi i := by
          have : (P.card : ℝ) ≤ B := by exact_mod_cast hP
          have := div_le_div_of_nonneg_right this hV0.le
          linarith
  · exact hΔ0
  · intro i hi p hp
    rw [if_pos hi]
    by_cases hpend : ∃ ℓ, (p, ℓ) ∈ P
    · rw [if_pos hpend, mul_zero]; exact hΔ0
    · rw [if_neg hpend, mul_one]
      unfold fcB
      rw [if_neg hpend]
      have := hΔ i i.2 p hp
      rw [nuP_eq hdisj i.2 hp] at this
      calc 1 / ((p : ℝ) + 1) / O.Vi i = 1 / (O.Vi i * ((p : ℝ) + 1)) := by
            rw [div_div, mul_comm]
        _ ≤ Δ := this


/-! ## 6. A linha absoluta da aresta, com valores prescritos -/

theorem card_Escolha : Fintype.card O.Escolha = (O.nA + 1) ^ O.J.card * 2 ^ O.J.card := by
  unfold Escolha
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_finset,
    Fintype.card_coe]

/-- A caixa dos vetores. -/
noncomputable def caixaV (Dd : ℝ) : Finset (ℕ × ℕ) :=
  Finset.Icc ⌈Dd * O.Y * O.M⌉₊ ⌊16 * Dd * O.Y * O.M⌋₊ ×ˢ Finset.Icc ⌈O.N⌉₊ ⌊2 * O.N⌋₊

theorem SM_caixa {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) : s.1.1 ∈ O.caixaV Dd := by
  have h := s.2
  unfold estadosM at h
  simp only [Finset.mem_filter, Finset.mem_product] at h
  unfold caixaV
  exact Finset.mem_product.mpr h.1.1

theorem caixaV_limites {Dd : ℝ} (hDYM : 0 < Dd * O.Y * O.M) :
    ∀ w ∈ O.caixaV Dd, ⌈Dd * O.Y * O.M⌉₊ ≤ w.1 ∧ w.1 ≤ ⌈Dd * O.Y * O.M⌉₊ + 15 * ⌈Dd * O.Y * O.M⌉₊ := by
  intro w hw
  unfold caixaV at hw
  obtain ⟨h1, _⟩ := Finset.mem_product.mp hw
  obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp h1
  refine ⟨h1a, ?_⟩
  have : ⌊16 * Dd * O.Y * O.M⌋₊ ≤ 16 * ⌈Dd * O.Y * O.M⌉₊ := by
    have e1 : (⌊16 * Dd * O.Y * O.M⌋₊ : ℝ) ≤ 16 * Dd * O.Y * O.M :=
      Nat.floor_le (by linarith)
    have e2 : Dd * O.Y * O.M ≤ (⌈Dd * O.Y * O.M⌉₊ : ℝ) := Nat.le_ceil _
    have : (⌊16 * Dd * O.Y * O.M⌋₊ : ℝ) ≤ 16 * (⌈Dd * O.Y * O.M⌉₊ : ℝ) := by nlinarith
    exact_mod_cast this
  omega

open Classical in
/-- **Linha absoluta da aresta média, com valores prescritos** (Lichtman (11.8), (11.17)). -/
theorem linha_transM {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) (hA0 : 0 < O.A₀) {Dd : ℝ} (hD : 0 < Dd) {B N : ℕ}
    (hDYM : 0 < Dd * O.Y * O.M) (s : O.SM Dd B) (e : ℕ)
    (A : Finset (Fin ((N + 1) * O.K0))) (q : Fin ((N + 1) * O.K0) → ℕ)
    (hA : ∀ a ∈ A, O.opE N a = e + 1) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.nuP p ≤ Δ) :
    ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.transM bwMedio Dd s.1 c s'.1‖ *
        ∏ a ∈ A, (if O.vAr Dd B N a s c s' = some (q a) then (1 : ℝ) else 0)
      ≤ 2 ^ O.J.card * (16 * (1 + ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) *
          (16 * O.L ^ (3 * O.A₀) / O.Y))) * (Δ ^ A.card * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) := by
  set Hs : ℝ := 1 + ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y)
    with hHs
  set Cb : ℝ := Δ ^ A.card * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i) with hCb
  have hCb0 : 0 ≤ Cb := by
    rw [hCb]
    apply mul_nonneg (pow_nonneg hΔ0 _)
    exact Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
  have hHs0 : 0 ≤ Hs := by
    rw [hHs]
    have hY := H.hY
    have hL3 : 0 ≤ O.L ^ (3 * O.A₀) := Real.rpow_nonneg (by linarith [H.hL]) _
    have : 0 ≤ 16 * O.L ^ (3 * O.A₀) / O.Y := div_nonneg (by linarith) hY.le
    have : 0 ≤ ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y) :=
      mul_nonneg (Nat.cast_nonneg _) this
    linarith
  have hk0 : (0 : ℝ) < (O.nA + 1 : ℝ) ^ O.J.card := by positivity
  -- cada escolha
  have hcada : ∀ c : O.Escolha, ∑ s' : O.SM Dd B, ‖O.transM bwMedio Dd s.1 c s'.1‖ *
      ∏ a ∈ A, (if O.vAr Dd B N a s c s' = some (q a) then (1 : ℝ) else 0)
      ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hs * Cb) := by
    intro c
    by_cases hj : ∀ x ∈ A, (O.posE N x).2 = 0
    swap
    · push Not at hj
      obtain ⟨x, hx, hx0⟩ := hj
      have hz : ∀ s' : O.SM Dd B,
          ∏ a ∈ A, (if O.vAr Dd B N a s c s' = some (q a) then (1 : ℝ) else 0) = 0 := by
        intro s'
        apply Finset.prod_eq_zero hx
        unfold vAr
        rw [if_neg hx0]
        simp
      simp only [hz, mul_zero, Finset.sum_const_zero]
      have : 0 ≤ 16 * Hs * Cb := by positivity
      positivity
    set ix : Fin ((N + 1) * O.K0) → O.J := fun x => (O.posE N x).1 with hix
    have hinj : Set.InjOn ix A := by
      intro x hx y hy hxy
      by_contra hne
      exact posE_inj N hne (by rw [hA x hx, hA y hy]) (Prod.ext hxy (by rw [hj x hx, hj y hy]))
    set I := A.image ix with hI
    have hIcard : I.card = A.card := Finset.card_image_of_injOn hinj
    set Q : O.J → ℕ := fun i => if h : ∃ x ∈ A, ix x = i then q (Classical.choose h) else 0
      with hQ
    have hQx : ∀ x ∈ A, Q (ix x) = q x := by
      intro x hx
      have h : ∃ y ∈ A, ix y = ix x := ⟨x, hx, rfl⟩
      simp only [hQ, dif_pos h]
      have hc := Classical.choose_spec h
      congr 1
      exact hinj hc.1 hx hc.2
    set v := s.1.1 with hv
    set t := s.1.2.1 with ht
    set P := s.1.2.2 with hP
    set d := prodTup (dPos t c.1) with hd
    have hd0 : 0 < d := prodTup_pos (dPos_mem_Tup (mem_SM s).1 c.1)
    -- o produto das prescrições
    have hpres : ∀ s' : O.SM Dd B,
        ∏ a ∈ A, (if O.vAr Dd B N a s c s' = some (q a) then (1 : ℝ) else 0)
        = ∏ i ∈ I, ((if ∃ ℓ, (bPos s'.1.2.1 c.1 i, ℓ) ∈ P then (0 : ℝ) else 1) *
            (if bPos s'.1.2.1 c.1 i = Q i then (1 : ℝ) else 0)) := by
      intro s'
      rw [hI, Finset.prod_image hinj]
      refine Finset.prod_congr rfl (fun x hx => ?_)
      rw [hQx x hx]
      unfold vAr
      rw [if_pos (hj x hx)]
      simp only [bPos, hix]
      by_cases hpd : ∃ ℓ, (s'.1.2.1 (O.posE N x).1 (c.1 (O.posE N x).1), ℓ) ∈ s.1.2.2
      · rw [if_pos hpd, if_pos hpd]; simp
      · rw [if_neg hpd, if_neg hpd, one_mul]
        by_cases hq : s'.1.2.1 (O.posE N x).1 (c.1 (O.posE N x).1) = q x
        · rw [if_pos hq, if_pos (by rw [hq])]
        · rw [if_neg hq, if_neg (fun h => hq (Option.some.inj h))]
    -- a função comparativa
    set hfac : O.J → ℕ → ℝ := fun i p => fcB P p / O.Vi i *
      (if i ∈ I then (if ∃ ℓ, (p, ℓ) ∈ P then 0 else 1) else 1) with hhfac
    set G : (ℕ × ℕ) × (O.J → ℕ) → ℝ := fun y =>
      (if (d : ℤ) ∣ detN v y.1 then
        ‖Hmin O.L O.A₀ O.Y (detN v y.1 / (d : ℤ)) (aProd y.2) (aProd (bPos t c.1))‖ else 0) *
      (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
      ((∏ i : O.J, hfac i (y.2 i)) * ∏ i ∈ I, (if y.2 i = Q i then (1 : ℝ) else 0)) with hG
    have hfac0 : ∀ i p, 0 ≤ hfac i p := by
      intro i p
      rw [hhfac]; dsimp only
      have := hV i i.2
      apply mul_nonneg (div_nonneg (fcB_nonneg _ _) this.le)
      split_ifs <;> norm_num
    have hG0 : ∀ y, 0 ≤ G y := by
      intro y
      rw [hG]; dsimp only
      apply mul_nonneg (mul_nonneg _ (by positivity))
      · apply mul_nonneg (Finset.prod_nonneg (fun i _ => hfac0 i _))
        exact Finset.prod_nonneg (fun i _ => by split_ifs <;> norm_num)
      · split_ifs <;> simp
    set supp := Finset.univ.filter (fun s' : O.SM Dd B =>
      compat c.1 t s'.1.2.1 ∧ s'.1.2.2 = O.memNova P c v t s'.1.2.1) with hsupp
    set φ : O.SM Dd B → (ℕ × ℕ) × (O.J → ℕ) := fun s' => (s'.1.1, bPos s'.1.2.1 c.1) with hφ
    have hφinj : Set.InjOn φ supp := by
      intro s1 h1 s2 h2 h12
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      have h12' : (s1.1.1, bPos s1.1.2.1 c.1) = (s2.1.1, bPos s2.1.2.1 c.1) := h12
      have hv12 : s1.1.1 = s2.1.1 :=
        congrArg (fun z : (ℕ × ℕ) × (O.J → ℕ) => z.1) h12'
      have hb12 : bPos s1.1.2.1 c.1 = bPos s2.1.2.1 c.1 :=
        congrArg (fun z : (ℕ × ℕ) × (O.J → ℕ) => z.2) h12'
      have hd12 : dPos s1.1.2.1 c.1 = dPos s2.1.2.1 c.1 := by
        rw [h1.2.1.1, h2.2.1.1]
      have ht12 : s1.1.2.1 = s2.1.2.1 := by
        rw [← ins_bPos_dPos s1.1.2.1 c.1, ← ins_bPos_dPos s2.1.2.1 c.1, hb12, hd12]
      have hP12 : s1.1.2.2 = s2.1.2.2 := by
        rw [h1.2.2, h2.2.2, ht12]
      exact Subtype.ext (Prod.ext hv12 (Prod.ext ht12 hP12))
    -- cota pontual
    have hpt : ∀ s' : O.SM Dd B, ‖O.transM bwMedio Dd s.1 c s'.1‖ *
        ∏ a ∈ A, (if O.vAr Dd B N a s c s' = some (q a) then (1 : ℝ) else 0)
        ≤ if s' ∈ supp then G (φ s') else 0 := by
      intro s'
      have hb := norm_transM_le H hV hD s.1 c s'.1
      have hpr0 : 0 ≤ ∏ a ∈ A, (if O.vAr Dd B N a s c s' = some (q a) then (1 : ℝ) else 0) :=
        Finset.prod_nonneg (fun a _ => by split_ifs <;> norm_num)
      by_cases hs' : s' ∈ supp
      · rw [if_pos hs']
        obtain ⟨hc', hm'⟩ := (Finset.mem_filter.mp hs').2
        rw [hpres s']
        by_cases hdv : (d : ℤ) ∣ detN v s'.1.1
        · rw [if_pos ⟨hc', hdv, hm'⟩] at hb
          have hprod : (∏ i : O.J, fcB P (s'.1.2.1 i (c.1 i)) / O.Vi i) *
              ∏ i ∈ I, ((if ∃ ℓ, (bPos s'.1.2.1 c.1 i, ℓ) ∈ P then (0 : ℝ) else 1) *
                (if bPos s'.1.2.1 c.1 i = Q i then (1 : ℝ) else 0))
              = (∏ i : O.J, hfac i (bPos s'.1.2.1 c.1 i)) *
                  ∏ i ∈ I, (if bPos s'.1.2.1 c.1 i = Q i then (1 : ℝ) else 0) := by
            rw [Finset.prod_mul_distrib, ← mul_assoc]
            congr 1
            rw [hhfac]; dsimp only
            rw [Finset.prod_mul_distrib]
            congr 1
            rw [Finset.prod_ite_mem, Finset.univ_inter]
          calc ‖O.transM bwMedio Dd s.1 c s'.1‖ *
                ∏ i ∈ I, ((if ∃ ℓ, (bPos s'.1.2.1 c.1 i, ℓ) ∈ P then (0 : ℝ) else 1) *
                  (if bPos s'.1.2.1 c.1 i = Q i then (1 : ℝ) else 0))
              ≤ (1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
                  (∏ i : O.J, fcB P (s'.1.2.1 i (c.1 i)) / O.Vi i) *
                  ‖Hmin O.L O.A₀ O.Y (detN v s'.1.1 / (d : ℤ))
                    (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos t c.1))‖) *
                ∏ i ∈ I, ((if ∃ ℓ, (bPos s'.1.2.1 c.1 i, ℓ) ∈ P then (0 : ℝ) else 1) *
                  (if bPos s'.1.2.1 c.1 i = Q i then (1 : ℝ) else 0)) := by
                apply mul_le_mul_of_nonneg_right hb
                exact Finset.prod_nonneg (fun i _ => by split_ifs <;> norm_num)
            _ = G (φ s') := by
                rw [hG, hφ]; dsimp only
                rw [if_pos hdv]
                rw [show (1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
                    (∏ i : O.J, fcB P (s'.1.2.1 i (c.1 i)) / O.Vi i) *
                    ‖Hmin O.L O.A₀ O.Y (detN v s'.1.1 / (d : ℤ))
                      (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos t c.1))‖) *
                    ∏ i ∈ I, ((if ∃ ℓ, (bPos s'.1.2.1 c.1 i, ℓ) ∈ P then (0 : ℝ) else 1) *
                      (if bPos s'.1.2.1 c.1 i = Q i then (1 : ℝ) else 0))
                  = ‖Hmin O.L O.A₀ O.Y (detN v s'.1.1 / (d : ℤ))
                      (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos t c.1))‖ *
                    (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
                    ((∏ i : O.J, fcB P (s'.1.2.1 i (c.1 i)) / O.Vi i) *
                    ∏ i ∈ I, ((if ∃ ℓ, (bPos s'.1.2.1 c.1 i, ℓ) ∈ P then (0 : ℝ) else 1) *
                      (if bPos s'.1.2.1 c.1 i = Q i then (1 : ℝ) else 0))) by ring]
                rw [hprod]
        · rw [if_neg (fun h => hdv h.2.1)] at hb
          have : ‖O.transM bwMedio Dd s.1 c s'.1‖ = 0 := le_antisymm hb (norm_nonneg _)
          rw [this, zero_mul]
          exact hG0 _
      · rw [if_neg hs']
        have hnot : ¬ (compat c.1 s.1.2.1 s'.1.2.1 ∧ (prodTup (dPos s.1.2.1 c.1) : ℤ) ∣ detN s.1.1 s'.1.1 ∧
            s'.1.2.2 = O.memNova s.1.2.2 c s.1.1 s.1.2.1 s'.1.2.1) := by
          rintro ⟨h1, _, h3⟩
          exact hs' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h3⟩)
        rw [if_neg hnot] at hb
        have : ‖O.transM bwMedio Dd s.1 c s'.1‖ = 0 := le_antisymm hb (norm_nonneg _)
        rw [this, zero_mul]
    -- a soma nos alvos
    have hvcop := (mem_SM s).2.2
    have hX1 : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hXv : ⌈Dd * O.Y * O.M⌉₊ ≤ v.1 := by
      have := SM_caixa s
      unfold caixaV at this
      exact (Finset.mem_Icc.mp (Finset.mem_product.mp this).1).1
    have halvo : ∀ a : O.J → ℕ, ∑ v' ∈ O.caixaV Dd,
        (if (d : ℤ) ∣ detN v v' then
          ‖Hmin O.L O.A₀ O.Y (detN v v' / (d : ℤ)) (aProd a) (aProd (bPos t c.1))‖ else 0) ≤ 16 * Hs := by
      intro a
      refine (soma_alvos_Hmin H.hY hvcop hX1 hXv (O.caixaV Dd) ⌈Dd * O.Y * O.M⌉₊
        (caixaV_limites hDYM) d hd0 _ _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact soma_Hmin_le H.hL hA0 H.hY _ _ _
    -- a soma nos primos
    have hPB : P.card ≤ B := by
      have := (mem_SM s).2.1
      unfold memorias at this
      exact (Finset.mem_filter.mp this).2
    have ha := soma_a_prescrita HS hV P hPB I Q hΔ0 hΔ
    calc ∑ s' : O.SM Dd B, ‖O.transM bwMedio Dd s.1 c s'.1‖ *
          ∏ a ∈ A, (if O.vAr Dd B N a s c s' = some (q a) then (1 : ℝ) else 0)
        ≤ ∑ s' : O.SM Dd B, (if s' ∈ supp then G (φ s') else 0) := Finset.sum_le_sum (fun s' _ => hpt s')
      _ = ∑ s' ∈ supp, G (φ s') := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ y ∈ supp.image φ, G y := (Finset.sum_image hφinj).symm
      _ ≤ ∑ y ∈ O.caixaV Dd ×ˢ Afam O.α O.x O.J, G y := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro y hy
            obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hy
            exact Finset.mem_product.mpr ⟨SM_caixa s', bPos_mem_Afam (mem_SM s').1 c.1⟩
          · intro y _ _; exact hG0 y
      _ = ∑ a ∈ Afam O.α O.x O.J, ∑ v' ∈ O.caixaV Dd, G (v', a) := by
          rw [Finset.sum_product, Finset.sum_comm]
      _ ≤ ∑ a ∈ Afam O.α O.x O.J, 16 * Hs * (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
            ((∏ i : O.J, hfac i (a i)) * ∏ i ∈ I, (if a i = Q i then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          rw [hG]; dsimp only
          set c₁ : ℝ := 1 / ((O.nA + 1 : ℝ) ^ O.J.card) with hc₁
          set c₂ : ℝ := (∏ i : O.J, hfac i (a i)) * ∏ i ∈ I, (if a i = Q i then (1 : ℝ) else 0)
            with hc₂
          have hpp : 0 ≤ c₂ :=
            mul_nonneg (Finset.prod_nonneg (fun i _ => hfac0 i _))
              (Finset.prod_nonneg (fun i _ => by split_ifs <;> norm_num))
          have hc10 : 0 ≤ c₁ := by rw [hc₁]; positivity
          have e : ∑ v' ∈ O.caixaV Dd, (if (d : ℤ) ∣ detN v v' then
                ‖Hmin O.L O.A₀ O.Y (detN v v' / (d : ℤ)) (aProd a) (aProd (bPos t c.1))‖ else 0)
                * c₁ * c₂
              = (∑ v' ∈ O.caixaV Dd, (if (d : ℤ) ∣ detN v v' then
                ‖Hmin O.L O.A₀ O.Y (detN v v' / (d : ℤ)) (aProd a) (aProd (bPos t c.1))‖ else 0))
                * c₁ * c₂ := by
            rw [Finset.sum_mul, Finset.sum_mul]
          rw [e]
          apply mul_le_mul_of_nonneg_right _ hpp
          exact mul_le_mul_of_nonneg_right (halvo a) hc10
      _ = 16 * Hs * (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) * ∑ a ∈ Afam O.α O.x O.J,
            ((∏ i : O.J, hfac i (a i)) * ∏ i ∈ I, (if a i = Q i then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum]
      _ ≤ 16 * Hs * (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
            (Δ ^ I.card * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) := by
          apply mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hs * Cb) := by
          rw [hIcard, hCb]; ring
  rw [Finset.sum_comm]
  calc ∑ c : O.Escolha, ∑ s' : O.SM Dd B, ‖O.transM bwMedio Dd s.1 c s'.1‖ *
        ∏ a ∈ A, (if O.vAr Dd B N a s c s' = some (q a) then (1 : ℝ) else 0)
      ≤ ∑ _c : O.Escolha, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hs * Cb) :=
        Finset.sum_le_sum (fun c _ => hcada c)
    _ = 2 ^ O.J.card * (16 * Hs) * Cb := by
        rw [Finset.sum_const, Finset.card_univ, card_Escolha, nsmul_eq_mul]
        push_cast
        field_simp


/-! ## 7. Ferramentas para a coluna -/

/-- `∏ ν` numa tupla inserida. -/
theorem prod_nu_ins {n : ℕ} (l : O.J → Fin (n + 1)) (g : O.J → ℕ) (dt : O.J → Fin n → ℕ) :
    ∏ i : O.J, ∏ j : Fin (n + 1), O.nuP (ins l g dt i j)
      = (∏ i : O.J, O.nuP (g i)) * ∏ i : O.J, ∏ j : Fin n, O.nuP (dt i j) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fin.prod_univ_succAbove _ (l i), ins_apply_same]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [ins_apply_succAbove]

end DadosOp

/-- Versão geral da soma nos alvos, para uma função `F ≥ 0` suportada em `Ks`. -/
theorem soma_alvos_gen {v : ℕ × ℕ} (hcop : Nat.Coprime v.1 v.2) {X : ℕ} (hX : 1 ≤ X)
    (hx : X ≤ v.1) (S : Finset (ℕ × ℕ)) (lo : ℕ) (hS : ∀ w ∈ S, lo ≤ w.1 ∧ w.1 ≤ lo + 15 * X)
    (d : ℕ) (hd : 0 < d) (Ks : Finset ℤ) (F : ℤ → ℝ) (hF0 : ∀ k, 0 ≤ F k)
    (hFs : ∀ k, F k ≠ 0 → k ∈ Ks) :
    ∑ w ∈ S, (if (d : ℤ) ∣ detN v w then F (detN v w / d) else 0) ≤ 16 * ∑ k ∈ Ks, F k := by
  classical
  have hsupp : ∀ w ∈ S, (if (d : ℤ) ∣ detN v w then F (detN v w / d) else 0)
      = if (d : ℤ) ∣ detN v w ∧ detN v w / d ∈ Ks then F (detN v w / d) else 0 := by
    intro w _
    by_cases h1 : (d : ℤ) ∣ detN v w
    · by_cases h2 : detN v w / d ∈ Ks
      · simp [h1, h2]
      · simp only [h1, true_and, h2, ↓reduceIte, and_false]
        by_contra hne
        exact h2 (hFs _ (fun h => hne (by rw [h])))
    · simp [h1]
  rw [Finset.sum_congr rfl hsupp, ← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => detN v w / d) (t := Ks)
    (fun w hw => (Finset.mem_filter.mp hw).2.2)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  calc ∑ w ∈ (S.filter (fun w => (d : ℤ) ∣ detN v w ∧ detN v w / d ∈ Ks)).filter
          (fun w => detN v w / d = k), F (detN v w / d)
      = ∑ w ∈ (S.filter (fun w => (d : ℤ) ∣ detN v w ∧ detN v w / d ∈ Ks)).filter
          (fun w => detN v w / d = k), F k := by
        refine Finset.sum_congr rfl (fun w hw => ?_)
        rw [(Finset.mem_filter.mp hw).2]
    _ = (((S.filter (fun w => (d : ℤ) ∣ detN v w ∧ detN v w / d ∈ Ks)).filter
          (fun w => detN v w / d = k)).card : ℝ) * F k := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 16 * F k := by
        apply mul_le_mul_of_nonneg_right _ (hF0 k)
        have hsub : (S.filter (fun w => (d : ℤ) ∣ detN v w ∧ detN v w / d ∈ Ks)).filter
            (fun w => detN v w / d = k) ⊆ S.filter (fun w => detN v w = d * k) := by
          intro w hw
          obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
          obtain ⟨hwS, hdv, _⟩ := Finset.mem_filter.mp hw1
          refine Finset.mem_filter.mpr ⟨hwS, ?_⟩
          rw [← hw2]
          exact (Int.mul_ediv_cancel' hdv).symm
        have := (Finset.card_le_card hsub).trans (card_alvos_det hcop hX hx S lo hS ((d : ℤ) * k))
        exact_mod_cast this

theorem detN_anti (v w : ℕ × ℕ) : detN w v = -detN v w := by unfold detN; ring

/-- Soma nas fontes (alvo fixo). -/
theorem soma_fontes_Hmin {L A₀ Y : ℝ} (hY : 0 < Y) {v' : ℕ × ℕ} (hcop : Nat.Coprime v'.1 v'.2)
    {X : ℕ} (hX : 1 ≤ X) (hx : X ≤ v'.1) (S : Finset (ℕ × ℕ)) (lo : ℕ)
    (hS : ∀ w ∈ S, lo ≤ w.1 ∧ w.1 ≤ lo + 15 * X) (d : ℕ) (hd : 0 < d) (a b : ℤ) :
    ∑ w ∈ S, (if (d : ℤ) ∣ detN w v' then ‖Hmin L A₀ Y (detN w v' / d) a b‖ else 0)
      ≤ 16 * ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, ‖Hmin L A₀ Y (-k) a b‖ := by
  have e : ∀ w ∈ S, (if (d : ℤ) ∣ detN w v' then ‖Hmin L A₀ Y (detN w v' / d) a b‖ else 0)
      = (if (d : ℤ) ∣ detN v' w then ‖Hmin L A₀ Y (-(detN v' w / d)) a b‖ else 0) := by
    intro w _
    rw [detN_anti v' w]
    by_cases h : (d : ℤ) ∣ detN v' w
    · rw [if_pos (dvd_neg.mpr h), if_pos h, Int.neg_ediv_of_dvd h]
    · rw [if_neg (fun h' => h (dvd_neg.mp h')), if_neg h]
  rw [Finset.sum_congr rfl e]
  apply soma_alvos_gen hcop hX hx S lo hS d hd _ (fun k => ‖Hmin L A₀ Y (-k) a b‖)
    (fun k => norm_nonneg _)
  intro k hk
  have habs := DadosOp.abs_lt_de_Hmin hY (fun h => hk (by rw [h, norm_zero]))
  rw [Finset.mem_Icc]
  rw [abs_lt] at habs
  push_cast at habs
  constructor
  · have : -(⌈9 * Y⌉ : ℝ) ≤ (k : ℝ) := by have := Int.le_ceil (9 * Y); linarith
    exact_mod_cast this
  · have : (k : ℝ) ≤ (⌈9 * Y⌉ : ℝ) := by have := Int.le_ceil (9 * Y); linarith
    exact_mod_cast this

theorem soma_Hmin_neg {L A₀ Y : ℝ} (hL : 1 ≤ L) (hA : 0 < A₀) (hY : 0 < Y) (a b : ℤ) :
    ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, ‖Hmin L A₀ Y (-k) a b‖
      ≤ 1 + ((Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉).card : ℝ) * (16 * L ^ (3 * A₀) / Y) := by
  have e : ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, ‖Hmin L A₀ Y (-k) a b‖
      = ∑ k ∈ (Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉).image (fun k => -k), ‖Hmin L A₀ Y k a b‖ := by
    rw [Finset.sum_image (fun x _ y _ h => neg_injective h)]
  rw [e]
  refine (DadosOp.soma_Hmin_le hL hA hY a b _).trans ?_
  rw [Finset.card_image_of_injective _ neg_injective]


namespace DadosOp

variable {O : DadosOp}

/-! ## 8. A razão das medidas fonte/alvo -/

open Classical in
/-- **Razão das medidas**: numa transição consistente com retas compatíveis,
`m(s)·∏ν(a)·∏_{S}ν(b) = m(s')·∏ν(b)·∏_{I}ν(a)` (I = intervalos com promoção). -/
theorem razao_medida (HS : O.HipSup) {Dd : ℝ} {B : ℕ} (s s' : O.SM Dd B) (c : O.Escolha)
    (hc : compat c.1 s.1.2.1 s'.1.2.1)
    (hm : s'.1.2.2 = O.memNova s.1.2.2 c s.1.1 s.1.2.1 s'.1.2.1)
    (hlin : ∀ i : O.J, ∀ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2 → ℓ = linP (s'.1.2.1 i (c.1 i)) s'.1.1) :
    O.medM s.1 * (∏ i : O.J, O.nuP (bPos s'.1.2.1 c.1 i)) *
        ∏ i ∈ c.2, O.nuP (bPos s.1.2.1 c.1 i)
      = O.medM s'.1 * (∏ i : O.J, O.nuP (bPos s.1.2.1 c.1 i)) *
        ∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (bPos s'.1.2.1 c.1 i, ℓ) ∈ s.1.2.2),
          O.nuP (bPos s'.1.2.1 c.1 i) := by
  set t := s.1.2.1 with ht
  set t' := s'.1.2.1 with ht'
  set P := s.1.2.2 with hP
  set P' := s'.1.2.2 with hP'
  set a := bPos t' c.1 with ha
  set b := bPos t c.1 with hb
  set I := Finset.univ.filter (fun i : O.J => ∃ ℓ, (a i, ℓ) ∈ P) with hI
  have hdt : dPos t' c.1 = dPos t c.1 := hc.1
  -- tuplas
  have htt : ∏ i : O.J, ∏ j : Fin (O.nA + 1), O.nuP (t i j)
      = (∏ i : O.J, O.nuP (b i)) * ∏ i : O.J, ∏ j : Fin O.nA, O.nuP (dPos t c.1 i j) := by
    rw [← prod_nu_ins c.1 b (dPos t c.1), hb, ins_bPos_dPos]
  have htt' : ∏ i : O.J, ∏ j : Fin (O.nA + 1), O.nuP (t' i j)
      = (∏ i : O.J, O.nuP (a i)) * ∏ i : O.J, ∏ j : Fin O.nA, O.nuP (dPos t c.1 i j) := by
    rw [← prod_nu_ins c.1 a (dPos t c.1), ha, ← hdt, ins_bPos_dPos]
  -- injetividade dos primos por intervalo
  have hinjB : Function.Injective b := by
    intro i i' h
    by_contra hne
    have hne' : (i : ℕ) ≠ i' := fun e => hne (Subtype.ext e)
    have h1 : b i ∈ Pint O.α O.x i := tup_mem s i (c.1 i)
    have h2 : b i' ∈ Pint O.α O.x i' := tup_mem s i' (c.1 i')
    rw [h] at h1
    exact Finset.disjoint_left.mp (Pint_disjoint HS.hx (HS.hJ1 i i.2) (HS.hJ1 i' i'.2) hne') h1 h2
  have hinjA : Function.Injective a := by
    intro i i' h
    by_contra hne
    have hne' : (i : ℕ) ≠ i' := fun e => hne (Subtype.ext e)
    have h1 : a i ∈ Pint O.α O.x i := tup_mem s' i (c.1 i)
    have h2 : a i' ∈ Pint O.α O.x i' := tup_mem s' i' (c.1 i')
    rw [h] at h1
    exact Finset.disjoint_left.mp (Pint_disjoint HS.hx (HS.hJ1 i i.2) (HS.hJ1 i' i'.2) hne') h1 h2
  -- as memórias
  set Pc := P.filter (fun q => ∀ i : O.J, q.1 ≠ t' i (c.1 i)) with hPc
  set St := c.2.image (fun i => (t i (c.1 i), linP (t i (c.1 i)) s.1.1)) with hSt
  have hP'eq : P' = Pc ∪ St := hm
  have hdisj : Disjoint Pc St := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq'
    have hqP := (Finset.mem_filter.mp hq).1
    exact (consist_SM s).1 _ hqP i (c.1 i) rfl
  have hPr : P.filter (fun q => ¬ ∀ i : O.J, q.1 ≠ t' i (c.1 i)) =
      I.image (fun i => (a i, linP (a i) s'.1.1)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, hI, Finset.mem_univ, true_and, not_forall,
      not_not]
    constructor
    · rintro ⟨hqP, i, hqi⟩
      refine ⟨i, ⟨q.2, ?_⟩, ?_⟩
      · rw [ha]; simp only [bPos]; rw [← hqi]; exact hqP
      · have hl := hlin i q.2 (by rw [← hqi]; exact hqP)
        rw [ha]; simp only [bPos]
        rw [← hqi] at hl ⊢
        rw [← hl]
    · rintro ⟨i, ⟨ℓ, hℓ⟩, rfl⟩
      refine ⟨?_, i, rfl⟩
      have hl := hlin i ℓ (by simpa [ha, bPos] using hℓ)
      rw [ha] at hℓ ⊢; simp only [bPos] at hℓ ⊢
      rw [← hl]; exact hℓ
  have hprodP : ∏ q ∈ P, O.nuP q.1 = (∏ q ∈ Pc, O.nuP q.1) * ∏ i ∈ I, O.nuP (a i) := by
    rw [← Finset.prod_filter_mul_prod_filter_not P (fun q => ∀ i : O.J, q.1 ≠ t' i (c.1 i)), hPr,
      Finset.prod_image]
    intro i _ i' _ h
    exact hinjA (congrArg Prod.fst h)
  have hprodP' : ∏ q ∈ P', O.nuP q.1 = (∏ q ∈ Pc, O.nuP q.1) * ∏ i ∈ c.2, O.nuP (b i) := by
    rw [hP'eq, Finset.prod_union hdisj, hSt, Finset.prod_image]
    · rfl
    · intro i _ i' _ h
      exact hinjB (congrArg Prod.fst h)
  unfold medM
  rw [← ht, ← ht', ← hP, ← hP', htt, htt', hprodP, hprodP']
  ring


open Classical in
/-- **A memória da fonte** é determinada pelo alvo, pelos primos que saem, pelo vetor da fonte e pelo
conjunto das promoções. -/
theorem decomp_fonte {Dd : ℝ} {B : ℕ} (s s' : O.SM Dd B) (c : O.Escolha)
    (hm : s'.1.2.2 = O.memNova s.1.2.2 c s.1.1 s.1.2.1 s'.1.2.1)
    (hlin : ∀ i : O.J, ∀ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2 → ℓ = linP (s'.1.2.1 i (c.1 i)) s'.1.1) :
    s.1.2.2 = (s'.1.2.2 \ c.2.image (fun i => (s.1.2.1 i (c.1 i), linP (s.1.2.1 i (c.1 i)) s.1.1))) ∪
      (Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2)).image
        (fun i => (s'.1.2.1 i (c.1 i), linP (s'.1.2.1 i (c.1 i)) s'.1.1)) := by
  set P := s.1.2.2 with hP
  set St := c.2.image (fun i => (s.1.2.1 i (c.1 i), linP (s.1.2.1 i (c.1 i)) s.1.1)) with hSt
  set Pc := P.filter (fun q => ∀ i : O.J, q.1 ≠ s'.1.2.1 i (c.1 i)) with hPcdef
  have hP'eq : s'.1.2.2 = Pc ∪ St := hm
  have hdisj : Disjoint Pc St := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq'
    exact (consist_SM s).1 _ (Finset.mem_filter.mp hq).1 i (c.1 i) rfl
  have hPc : s'.1.2.2 \ St = Pc := by
    rw [hP'eq, Finset.union_sdiff_cancel_right hdisj]
  rw [hPc]
  ext q
  simp only [Finset.mem_union, hPcdef, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hq
    by_cases h : ∀ i : O.J, q.1 ≠ s'.1.2.1 i (c.1 i)
    · exact Or.inl ⟨hq, h⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      right
      refine ⟨i, ⟨q.2, by rw [← hi]; exact hq⟩, ?_⟩
      have hl := hlin i q.2 (by rw [← hi]; exact hq)
      rw [← hi] at hl ⊢
      rw [← hl]
  · rintro (⟨hq, _⟩ | ⟨i, ⟨ℓ, hℓ⟩, rfl⟩)
    · exact hq
    · have hl := hlin i ℓ hℓ
      rw [← hl]; exact hℓ


/-! ## 9. A coluna absoluta -/

open Classical in
/-- Do peso não nulo: as condições da transição e a compatibilidade das retas guardadas. -/
theorem cond_de_transM {Dd : ℝ} (σ : O.EstM) (c : O.Escolha) (σ' : O.EstM)
    (h : O.transM bwMedio Dd σ c σ' ≠ 0) :
    compat c.1 σ.2.1 σ'.2.1 ∧ (prodTup (dPos σ.2.1 c.1) : ℤ) ∣ detN σ.1 σ'.1 ∧
      σ'.2.2 = O.memNova σ.2.2 c σ.1 σ.2.1 σ'.2.1 ∧
      ∀ i : O.J, ∀ ℓ, (σ'.2.1 i (c.1 i), ℓ) ∈ σ.2.2 → ℓ = linP (σ'.2.1 i (c.1 i)) σ'.1 := by
  unfold transM at h
  split_ifs at h with hc
  · obtain ⟨h1, _, _, h4, h5, _, _⟩ := hc
    refine ⟨h1, h4, h5, ?_⟩
    intro i ℓ hℓ
    have hf : ∏ i : O.J, fatorChega bwMedio σ.2.2 (σ'.2.1 i (c.1 i)) σ'.1 ≠ 0 := by
      intro h0
      apply h
      rw [h0]; simp
    have hfi := (Finset.prod_ne_zero_iff.mp hf) i (Finset.mem_univ _)
    unfold fatorChega at hfi
    rw [if_pos ⟨ℓ, hℓ⟩] at hfi
    by_contra hne
    apply hfi
    rw [if_neg]
    push Not
    exact ⟨ℓ, hℓ, hne⟩
  · exact absurd rfl h


/-- Álgebra da cota pontual da coluna. -/
theorem alg_coluna {T k G Iv X W Z Yv F Hn ms ms' : ℝ} (hT : T ≤ k * G * Hn)
    (hG : G = Iv * (X / W)) (hF : F = Z / Yv) (hraz : ms * X * Yv = ms' * Z * W)
    (hms' : 0 < ms') (hms : 0 ≤ ms) (hW : 0 < W) (hYv : 0 < Yv) :
    T * ms / ms' ≤ k * Iv * F * Hn := by
  rw [hF, div_le_iff₀ hms']
  have e0 : ms * X / W = ms' * Z / Yv := (div_eq_div_iff hW.ne' hYv.ne').mpr hraz
  have e : k * (Iv * (X / W)) * Hn * ms = k * Iv * (Z / Yv) * Hn * ms' := by
    calc k * (Iv * (X / W)) * Hn * ms = k * Iv * Hn * (ms * X / W) := by ring
      _ = k * Iv * Hn * (ms' * Z / Yv) := by rw [e0]
      _ = k * Iv * (Z / Yv) * Hn * ms' := by ring
  calc T * ms ≤ k * G * Hn * ms := mul_le_mul_of_nonneg_right hT hms
    _ = k * (Iv * (X / W)) * Hn * ms := by rw [hG]
    _ = k * Iv * (Z / Yv) * Hn * ms' := e

open Classical in
/-- **Cota pontual da coluna**: numa transição de peso não nulo,
`‖T‖·m(s)/m(s') ≤ (nA+1)^{-k}·∏_{I}V_i^{-1}·∏_i(guardado ou ν)·‖H‖`, com `I` = intervalos cujo
primo que chega estava pendente na fonte. -/
theorem coluna_pontual {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (s s' : O.SM Dd B)
    (c : O.Escolha) (hne : O.transM bwMedio Dd s.1 c s'.1 ≠ 0) :
    ‖O.transM bwMedio Dd s.1 c s'.1‖ * O.medM s.1 / O.medM s'.1 ≤
      (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
      (∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
        1 / O.Vi i) *
      (∏ i : O.J, (if i ∈ c.2 then
        (if ∃ ℓ, (s.1.2.1 i (c.1 i), ℓ) ∈ s'.1.2.2 then (1 : ℝ) else 0)
        else O.nuP (s.1.2.1 i (c.1 i)))) *
      ‖Hmin O.L O.A₀ O.Y (detN s.1.1 s'.1.1 / ((prodTup (dPos s'.1.2.1 c.1) : ℕ) : ℤ))
        (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))‖ := by
  have hdisj : ∀ i ∈ O.J, ∀ i' ∈ O.J, i ≠ i' → Disjoint (Pint O.α O.x i) (Pint O.α O.x i') :=
    fun i hi i' hi' h => Pint_disjoint HS.hx (HS.hJ1 i hi) (HS.hJ1 i' hi') h
  obtain ⟨hc, hdv, hm, hl⟩ := cond_de_transM s.1 c s'.1 hne
  have hb1 := norm_transM_le H hV hD s.1 c s'.1
  rw [if_pos ⟨hc, hdv, hm⟩] at hb1
  have hdt : dPos s'.1.2.1 c.1 = dPos s.1.2.1 c.1 := hc.1
  rw [← hdt] at hb1
  have hraz : O.medM s.1 * (∏ i : O.J, O.nuP (s'.1.2.1 i (c.1 i))) *
        ∏ i ∈ c.2, O.nuP (s.1.2.1 i (c.1 i))
      = O.medM s'.1 * (∏ i : O.J, O.nuP (s.1.2.1 i (c.1 i))) *
        ∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
          O.nuP (s'.1.2.1 i (c.1 i)) := razao_medida HS s s' c hc hm hl
  -- os primos que chegam
  have hfc : ∏ i : O.J, fcB s.1.2.2 (s'.1.2.1 i (c.1 i)) / O.Vi i
      = (∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
          1 / O.Vi i) *
        ((∏ i : O.J, O.nuP (s'.1.2.1 i (c.1 i))) /
          ∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
            O.nuP (s'.1.2.1 i (c.1 i))) := by
    have e1 : ∀ i : O.J, fcB s.1.2.2 (s'.1.2.1 i (c.1 i)) / O.Vi i =
        if (∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) then 1 / O.Vi i
        else O.nuP (s'.1.2.1 i (c.1 i)) := by
      intro i
      unfold fcB
      by_cases hi : ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi, nuP_eq hdisj i.2 (tup_mem s' i (c.1 i)), div_div, mul_comm]
    rw [Finset.prod_congr rfl (fun i _ => e1 i), Finset.prod_ite]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2)
      (fun i : O.J => O.nuP (s'.1.2.1 i (c.1 i)))]
    have hIpos : 0 < ∏ i ∈ Finset.univ.filter
        (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2), O.nuP (s'.1.2.1 i (c.1 i)) :=
      Finset.prod_pos (fun i _ => nuP_pos HS hV i.2 (tup_mem s' i (c.1 i)))
    rw [mul_div_cancel_left₀ _ hIpos.ne']
  -- os primos que saem
  have hbfac : ∏ i : O.J, (if i ∈ c.2 then
        (if ∃ ℓ, (s.1.2.1 i (c.1 i), ℓ) ∈ s'.1.2.2 then (1 : ℝ) else 0)
        else O.nuP (s.1.2.1 i (c.1 i)))
      = (∏ i : O.J, O.nuP (s.1.2.1 i (c.1 i))) / ∏ i ∈ c.2, O.nuP (s.1.2.1 i (c.1 i)) := by
    have e2 : ∀ i : O.J, (if i ∈ c.2 then
        (if ∃ ℓ, (s.1.2.1 i (c.1 i), ℓ) ∈ s'.1.2.2 then (1 : ℝ) else 0)
        else O.nuP (s.1.2.1 i (c.1 i))) = if i ∈ c.2 then 1 else O.nuP (s.1.2.1 i (c.1 i)) := by
      intro i
      by_cases h1 : i ∈ c.2
      · have h2 : ∃ ℓ, (s.1.2.1 i (c.1 i), ℓ) ∈ s'.1.2.2 := by
          refine ⟨linP (s.1.2.1 i (c.1 i)) s.1.1, ?_⟩
          rw [hm]
          unfold memNova
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, h1, rfl⟩)
        rw [if_pos h1, if_pos h2, if_pos h1]
      · rw [if_neg h1, if_neg h1]
    rw [Finset.prod_congr rfl (fun i _ => e2 i), Finset.prod_ite, Finset.prod_const_one, one_mul]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : O.J => i ∈ c.2)
      (fun i : O.J => O.nuP (s.1.2.1 i (c.1 i)))]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hYpos : 0 < ∏ i ∈ c.2, O.nuP (s.1.2.1 i (c.1 i)) :=
      Finset.prod_pos (fun i _ => nuP_pos HS hV i.2 (tup_mem s i (c.1 i)))
    rw [mul_div_cancel_left₀ _ hYpos.ne']
  have hWpos : 0 < ∏ i ∈ Finset.univ.filter
      (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2), O.nuP (s'.1.2.1 i (c.1 i)) :=
    Finset.prod_pos (fun i _ => nuP_pos HS hV i.2 (tup_mem s' i (c.1 i)))
  have hYpos : 0 < ∏ i ∈ c.2, O.nuP (s.1.2.1 i (c.1 i)) :=
    Finset.prod_pos (fun i _ => nuP_pos HS hV i.2 (tup_mem s i (c.1 i)))
  exact alg_coluna hb1 hfc hbfac hraz (medM_pos HS hV s') (medM_pos HS hV s).le hWpos hYpos


open Classical in
/-- **Coluna absoluta da aresta média** (Lichtman (11.8), lado do adjunto). -/
theorem coluna_transM {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) (hA0 : 0 < O.A₀) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ}
    (hDYM : 0 < Dd * O.Y * O.M) (s' : O.SM Dd B) :
    ∑ s : O.SM Dd B, ∑ c : O.Escolha, ‖O.transM bwMedio Dd s.1 c s'.1‖ * O.medM s.1 / O.medM s'.1
      ≤ 2 ^ O.J.card * (16 * (1 + ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) *
          (16 * O.L ^ (3 * O.A₀) / O.Y))) *
          ((1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i)) := by
  set Hs : ℝ := 1 + ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y)
    with hHs
  set Cb : ℝ := (1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i) with hCb
  have hY := H.hY
  have hHs0 : 0 ≤ Hs := by
    have hL3 : 0 ≤ O.L ^ (3 * O.A₀) := Real.rpow_nonneg (by linarith [H.hL]) _
    have : 0 ≤ 16 * O.L ^ (3 * O.A₀) / O.Y := div_nonneg (by linarith) hY.le
    have : 0 ≤ ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y) :=
      mul_nonneg (Nat.cast_nonneg _) this
    rw [hHs]; linarith
  have hCb0 : 0 ≤ Cb := by
    rw [hCb]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => by
      have := hV i i.2; positivity))
  have hcada : ∀ c : O.Escolha, ∑ s : O.SM Dd B, ‖O.transM bwMedio Dd s.1 c s'.1‖ * O.medM s.1 /
      O.medM s'.1 ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hs * Cb) := by
    intro c
    set v' := s'.1.1 with hv'
    set t' := s'.1.2.1 with ht'
    set P' := s'.1.2.2 with hP'
    set a := bPos t' c.1 with ha
    set d := prodTup (dPos t' c.1) with hd
    have hd0 : 0 < d := prodTup_pos (dPos_mem_Tup (mem_SM s').1 c.1)
    set Φ : (ℕ × ℕ) × (O.J → ℕ) × Finset O.J → ℝ := fun y =>
      (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) * (∏ i ∈ y.2.2, 1 / O.Vi i) *
      (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (y.2.1 i, ℓ) ∈ P' then (1 : ℝ) else 0)
        else O.nuP (y.2.1 i))) *
      (if (d : ℤ) ∣ detN y.1 v' then
        ‖Hmin O.L O.A₀ O.Y (detN y.1 v' / (d : ℤ)) (aProd a) (aProd y.2.1)‖ else 0) with hΦ
    have hΦ0 : ∀ y, 0 ≤ Φ y := by
      intro y
      rw [hΦ]; dsimp only
      apply mul_nonneg (mul_nonneg (mul_nonneg (by positivity) _) _)
      · split_ifs <;> simp
      · exact Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
      · exact Finset.prod_nonneg (fun i _ => by split_ifs <;> first | exact nuP_nonneg hV _ | norm_num)
    set ψ : O.SM Dd B → (ℕ × ℕ) × (O.J → ℕ) × Finset O.J := fun s =>
      (s.1.1, bPos s.1.2.1 c.1, Finset.univ.filter (fun i : O.J => ∃ ℓ, (t' i (c.1 i), ℓ) ∈ s.1.2.2))
      with hψ
    set supp := Finset.univ.filter (fun s : O.SM Dd B => O.transM bwMedio Dd s.1 c s'.1 ≠ 0)
      with hsupp
    have hψinj : Set.InjOn ψ supp := by
      intro s1 h1 s2 h2 h12
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      obtain ⟨hc1, _, hm1, hl1⟩ := cond_de_transM s1.1 c s'.1 h1.2
      obtain ⟨hc2, _, hm2, hl2⟩ := cond_de_transM s2.1 c s'.1 h2.2
      have h12' : (s1.1.1, bPos s1.1.2.1 c.1,
          Finset.univ.filter (fun i : O.J => ∃ ℓ, (t' i (c.1 i), ℓ) ∈ s1.1.2.2)) =
          (s2.1.1, bPos s2.1.2.1 c.1,
          Finset.univ.filter (fun i : O.J => ∃ ℓ, (t' i (c.1 i), ℓ) ∈ s2.1.2.2)) := h12
      have hv12 : s1.1.1 = s2.1.1 := congrArg (fun z : (ℕ × ℕ) × (O.J → ℕ) × Finset O.J => z.1) h12'
      have hb12 : bPos s1.1.2.1 c.1 = bPos s2.1.2.1 c.1 :=
        congrArg (fun z : (ℕ × ℕ) × (O.J → ℕ) × Finset O.J => z.2.1) h12'
      have hI12 := congrArg (fun z : (ℕ × ℕ) × (O.J → ℕ) × Finset O.J => z.2.2) h12'
      have ht12 : s1.1.2.1 = s2.1.2.1 := by
        rw [← ins_bPos_dPos s1.1.2.1 c.1, ← ins_bPos_dPos s2.1.2.1 c.1, hb12, ← hc1.1, ← hc2.1]
      have hP12 : s1.1.2.2 = s2.1.2.2 := by
        rw [decomp_fonte s1 s' c hm1 hl1, decomp_fonte s2 s' c hm2 hl2, ht12, hv12]
        simp only at hI12
        rw [hI12]
      exact Subtype.ext (Prod.ext hv12 (Prod.ext ht12 hP12))
    -- cota pontual
    have hpt : ∀ s : O.SM Dd B, ‖O.transM bwMedio Dd s.1 c s'.1‖ * O.medM s.1 / O.medM s'.1
        ≤ if s ∈ supp then Φ (ψ s) else 0 := by
      intro s
      by_cases hs : s ∈ supp
      · rw [if_pos hs]
        have hne := (Finset.mem_filter.mp hs).2
        obtain ⟨hc, hdv, _, _⟩ := cond_de_transM s.1 c s'.1 hne
        have hdv' : ((prodTup (dPos s'.1.2.1 c.1) : ℕ) : ℤ) ∣ detN s.1.1 s'.1.1 := by
          rw [hc.1]; exact hdv
        have hΦs : Φ (ψ s) = (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
            (∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
              1 / O.Vi i) *
            (∏ i : O.J, (if i ∈ c.2 then
              (if ∃ ℓ, (s.1.2.1 i (c.1 i), ℓ) ∈ s'.1.2.2 then (1 : ℝ) else 0)
              else O.nuP (s.1.2.1 i (c.1 i)))) *
            (if ((prodTup (dPos s'.1.2.1 c.1) : ℕ) : ℤ) ∣ detN s.1.1 s'.1.1 then
              ‖Hmin O.L O.A₀ O.Y (detN s.1.1 s'.1.1 / ((prodTup (dPos s'.1.2.1 c.1) : ℕ) : ℤ))
                (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))‖ else 0) := rfl
        rw [hΦs, if_pos hdv']
        exact coluna_pontual H HS hV hD s s' c hne
      · rw [if_neg hs]
        have h0 : O.transM bwMedio Dd s.1 c s'.1 = 0 := by
          by_contra h
          exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [h0, norm_zero, zero_mul, zero_div]
    -- a soma nas fontes
    have hv'cop : Nat.Coprime v'.1 v'.2 := (mem_SM s').2.2
    have hX1 : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hXv : ⌈Dd * O.Y * O.M⌉₊ ≤ v'.1 := by
      have := SM_caixa s'
      unfold caixaV at this
      exact (Finset.mem_Icc.mp (Finset.mem_product.mp this).1).1
    have hfonte : ∀ bb : O.J → ℕ, ∑ v ∈ O.caixaV Dd,
        (if (d : ℤ) ∣ detN v v' then
          ‖Hmin O.L O.A₀ O.Y (detN v v' / (d : ℤ)) (aProd a) (aProd bb)‖ else 0) ≤ 16 * Hs := by
      intro bb
      refine (soma_fontes_Hmin H.hY hv'cop hX1 hXv (O.caixaV Dd) ⌈Dd * O.Y * O.M⌉₊
        (caixaV_limites hDYM) d hd0 _ _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact soma_Hmin_neg H.hL hA0 H.hY _ _
    -- a soma nos primos que saem
    have hPB : P'.card ≤ B := by
      have := (mem_SM s').2.1
      unfold memorias at this
      exact (Finset.mem_filter.mp this).2
    have hsomab : ∑ bb ∈ Afam O.α O.x O.J, ∏ i : O.J, (if i ∈ c.2 then
          (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP (bb i))
        ≤ (1 + (B : ℝ)) ^ O.J.card := by
      have e : ∑ bb ∈ Afam O.α O.x O.J, ∏ i : O.J, (if i ∈ c.2 then
          (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP (bb i))
          = ∏ i : O.J, ∑ p ∈ Pint O.α O.x i,
            (if i ∈ c.2 then (if ∃ ℓ, (p, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP p) := by
        unfold Afam
        rw [Finset.prod_univ_sum]
      rw [e]
      calc ∏ i : O.J, ∑ p ∈ Pint O.α O.x i,
            (if i ∈ c.2 then (if ∃ ℓ, (p, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP p)
          ≤ ∏ _i : O.J, (1 + (B : ℝ)) := by
            apply Finset.prod_le_prod₀
            · intro i _
              apply Finset.sum_nonneg
              intro p _
              split_ifs <;> first | exact nuP_nonneg hV _ | norm_num
            · intro i _
              by_cases hi : i ∈ c.2
              · simp only [hi, ↓reduceIte]
                rw [Finset.sum_boole]
                have := card_pendentes_le P' (Pint O.α O.x i)
                have h2 : (((Pint O.α O.x i).filter (fun p => ∃ ℓ, (p, ℓ) ∈ P')).card : ℝ) ≤ B := by
                  exact_mod_cast this.trans hPB
                linarith
              · simp only [hi, ↓reduceIte]
                have h1 : ∑ p ∈ Pint O.α O.x i, O.nuP p ≤ ∑ p ∈ Pint O.α O.x i, O.wP i p :=
                  Finset.sum_le_sum (fun p hp => nuP_le_wP HS hV i.2 hp)
                rw [soma_wP (hV i i.2)] at h1
                have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
                linarith
        _ = (1 + (B : ℝ)) ^ O.J.card := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    -- a soma nos conjuntos de promoções
    have hsomaI : ∑ I : Finset O.J, ∏ i ∈ I, 1 / O.Vi i = ∏ i : O.J, (1 + 1 / O.Vi i) := by
      rw [Finset.prod_one_add, Finset.powerset_univ]
    calc ∑ s : O.SM Dd B, ‖O.transM bwMedio Dd s.1 c s'.1‖ * O.medM s.1 / O.medM s'.1
        ≤ ∑ s : O.SM Dd B, (if s ∈ supp then Φ (ψ s) else 0) :=
          Finset.sum_le_sum (fun s _ => hpt s)
      _ = ∑ s ∈ supp, Φ (ψ s) := by rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ y ∈ supp.image ψ, Φ y := (Finset.sum_image hψinj).symm
      _ ≤ ∑ y ∈ O.caixaV Dd ×ˢ (Afam O.α O.x O.J ×ˢ (Finset.univ : Finset (Finset O.J))), Φ y := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro y hy
            obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
            exact Finset.mem_product.mpr ⟨SM_caixa s, Finset.mem_product.mpr
              ⟨bPos_mem_Afam (mem_SM s).1 c.1, Finset.mem_univ _⟩⟩
          · intro y _ _; exact hΦ0 y
      _ = ∑ I : Finset O.J, ∑ bb ∈ Afam O.α O.x O.J, ∑ v ∈ O.caixaV Dd, Φ (v, bb, I) := by
          rw [Finset.sum_product, Finset.sum_comm, Finset.sum_product, Finset.sum_comm]
      _ ≤ ∑ I : Finset O.J, ∑ bb ∈ Afam O.α O.x O.J,
            1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i ∈ I, 1 / O.Vi i) *
            (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
              else O.nuP (bb i))) * (16 * Hs) := by
          refine Finset.sum_le_sum (fun I _ => Finset.sum_le_sum (fun bb _ => ?_))
          have hA0 : (0 : ℝ) ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i ∈ I, 1 / O.Vi i) *
              (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                else O.nuP (bb i))) := by
            apply mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => by
              have := hV i i.2; positivity)))
            exact Finset.prod_nonneg (fun i _ => by
              split_ifs <;> first | exact nuP_nonneg hV _ | norm_num)
          have e := Finset.mul_sum (O.caixaV Dd) (fun v => if (d : ℤ) ∣ detN v v' then
              ‖Hmin O.L O.A₀ O.Y (detN v v' / (d : ℤ)) (aProd a) (aProd bb)‖ else 0)
            (1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i ∈ I, 1 / O.Vi i) *
              (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                else O.nuP (bb i))))
          calc ∑ v ∈ O.caixaV Dd, Φ (v, bb, I)
              = ∑ v ∈ O.caixaV Dd, (1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i ∈ I, 1 / O.Vi i) *
                  (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                    else O.nuP (bb i)))) * (if (d : ℤ) ∣ detN v v' then
                  ‖Hmin O.L O.A₀ O.Y (detN v v' / (d : ℤ)) (aProd a) (aProd bb)‖ else 0) := rfl
            _ = _ := e.symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (hfonte bb) hA0
      _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hs) *
            ((∑ I : Finset O.J, ∏ i ∈ I, 1 / O.Vi i) *
              ∑ bb ∈ Afam O.α O.x O.J, ∏ i : O.J, (if i ∈ c.2 then
                (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP (bb i))) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun I _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun bb _ => ?_)
          ring
      _ ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hs) *
            ((∏ i : O.J, (1 + 1 / O.Vi i)) * (1 + (B : ℝ)) ^ O.J.card) := by
          rw [hsomaI]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left hsomab
          exact Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
      _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hs * Cb) := by rw [hCb]; ring
  rw [Finset.sum_comm]
  calc ∑ c : O.Escolha, ∑ s : O.SM Dd B, ‖O.transM bwMedio Dd s.1 c s'.1‖ * O.medM s.1 /
        O.medM s'.1
      ≤ ∑ _c : O.Escolha, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hs * Cb) :=
        Finset.sum_le_sum (fun c _ => hcada c)
    _ = 2 ^ O.J.card * (16 * Hs) * Cb := by
        rw [Finset.sum_const, Finset.card_univ, card_Escolha, nsmul_eq_mul]
        push_cast
        field_simp



/-! ## 10. As cotas cruas na forma de `momento_medio_le` -/

/-- A constante `H_s` é não negativa. -/
theorem Hs_nonneg {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) :
    0 ≤ 1 + ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y) := by
  have hY := H.hY
  have hL3 : 0 ≤ O.L ^ (3 * O.A₀) := Real.rpow_nonneg (by linarith [H.hL]) _
  have h1 : 0 ≤ 16 * O.L ^ (3 * O.A₀) / O.Y := div_nonneg (by linarith) hY.le
  have h2 : 0 ≤ ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y) :=
    mul_nonneg (Nat.cast_nonneg _) h1
  linarith

/-- A constante crua da linha: `Rcru = 2^k·16·H_s·∏_i(1 + B/V_i)`. -/
noncomputable def Rcru (B : ℕ) : ℝ :=
  2 ^ O.J.card * (16 * (1 + ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) *
    (16 * O.L ^ (3 * O.A₀) / O.Y))) * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i)

/-- A constante crua da coluna: `Ccru = 2^k·16·H_s·(1+B)^k·∏_i(1 + 1/V_i)`. -/
noncomputable def Ccru (B : ℕ) : ℝ :=
  2 ^ O.J.card * (16 * (1 + ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) *
    (16 * O.L ^ (3 * O.A₀) / O.Y))) * ((1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i))

theorem Rcru_nonneg {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) (B : ℕ) : 0 ≤ O.Rcru B := by
  unfold Rcru
  have := Hs_nonneg H
  apply mul_nonneg (mul_nonneg (by positivity) (by linarith))
  exact Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)

theorem Ccru_nonneg {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) (B : ℕ) : 0 ≤ O.Ccru B := by
  unfold Ccru
  have := Hs_nonneg H
  apply mul_nonneg (mul_nonneg (by positivity) (by linarith))
  exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => by
    have := hV i i.2; positivity))

/-- `ν ≤ 1` nos primos dos intervalos. -/
theorem nuP_le_one (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) :
    ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.nuP p ≤ 1 := by
  intro i hi p hp
  calc O.nuP p ≤ O.wP i p := nuP_le_wP HS hV hi hp
    _ ≤ ∑ q ∈ Pint O.α O.x i, O.wP i q :=
        Finset.single_le_sum (f := fun q => O.wP i q)
          (fun q _ => div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg q) (hV i hi).le)) hp
    _ = 1 := soma_wP (hV i hi)

open Classical in
/-- **Linha crua com valores prescritos** na forma da hipótese `hAr` de `momento_medio_le`,
com `Rr = Rcru B`. -/
theorem linha_prescrita {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) (hA0 : 0 < O.A₀) {Dd : ℝ} (hD : 0 < Dd) {B N : ℕ}
    (hDYM : 0 < Dd * O.Y * O.M) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.nuP p ≤ Δ) :
    ∀ (s : O.SM Dd B) (e : ℕ) (A : Finset (Fin ((N + 1) * O.K0)))
      (q : Fin ((N + 1) * O.K0) → ℕ), (∀ a ∈ A, O.opE N a = e + 1) →
      ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.transM bwMedio Dd s.1 c s'.1‖ *
        ∏ a ∈ A, (if O.vAr Dd B N a s c s' = some (q a) then (1 : ℝ) else 0)
        ≤ O.Rcru B * Δ ^ A.card := by
  intro s e A q hA
  have h := linha_transM H HS hV hA0 hD hDYM s e A q hA hΔ0 hΔ
  have e1 : O.Rcru B * Δ ^ A.card = 2 ^ O.J.card * (16 * (1 +
      ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y))) *
      (Δ ^ A.card * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) := by
    unfold Rcru; ring
  rw [e1]; exact h

open Classical in
/-- **Norma crua da aresta média** com fase limitada (Schur, peso `w = 1`):
`‖E·χ‖² ≤ Rcru·Ccru` para `|χ| ≤ 1` — a hipótese `hKc` de `momento_medio_le` com `ρc² = Rcru·Ccru`. -/
theorem norma_crua {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) (hA0 : 0 < O.A₀) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ}
    (hDYM : 0 < Dd * O.Y * O.M)
    (χ : O.SM Dd B → O.Escolha → O.SM Dd B → ℂ) (hχ : ∀ s c s', ‖χ s c s'‖ ≤ 1)
    (u : O.SM Dd B → ℂ) :
    norma2 (fun s => O.medM s.1)
      (opK (fun s c s' => O.transM bwMedio Dd s.1 c s'.1 * χ s c s') u)
        ≤ O.Rcru B * O.Ccru B * norma2 (fun s => O.medM s.1) u := by
  have hm : ∀ s : O.SM Dd B, 0 < O.medM s.1 := fun s => medM_pos HS hV s
  refine schur_opK hm (w := fun _ => (1 : ℝ)) (fun _ => one_pos) _ (Rcru_nonneg H hV B) ?_ ?_ u
  · intro s
    have hl := linha_transM H HS hV hA0 hD hDYM (N := 0) s 0 ∅ (fun _ => 0) (by simp)
      zero_le_one (nuP_le_one HS hV)
    simp only [Finset.prod_empty, mul_one, Finset.card_empty, pow_zero, one_mul] at hl
    calc ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.transM bwMedio Dd s.1 c s'.1 * χ s c s'‖ * 1
        ≤ ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.transM bwMedio Dd s.1 c s'.1‖ := by
          apply Finset.sum_le_sum; intro s' _
          apply Finset.sum_le_sum; intro c _
          rw [mul_one, norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hχ s c s')
      _ ≤ _ := hl
      _ = O.Rcru B * 1 := by unfold Rcru; ring
  · intro s'
    have hc := coluna_transM H HS hV hA0 hD hDYM s'
    calc ∑ s : O.SM Dd B, ∑ c : O.Escolha, ‖O.transM bwMedio Dd s.1 c s'.1 * χ s c s'‖ * 1 *
          O.medM s.1 / O.medM s'.1
        ≤ ∑ s : O.SM Dd B, ∑ c : O.Escolha, ‖O.transM bwMedio Dd s.1 c s'.1‖ * O.medM s.1 /
          O.medM s'.1 := by
          apply Finset.sum_le_sum; intro s _
          apply Finset.sum_le_sum; intro c _
          rw [mul_one, norm_mul]
          apply div_le_div_of_nonneg_right _ (hm s').le
          apply mul_le_mul_of_nonneg_right _ (hm s).le
          exact mul_le_of_le_one_right (norm_nonneg _) (hχ s c s')
      _ ≤ _ := hc
      _ = O.Ccru B * 1 := by unfold Ccru; ring

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.coluna_transM
#print axioms H1Lichtman.DadosOp.linha_prescrita
#print axioms H1Lichtman.DadosOp.norma_crua
