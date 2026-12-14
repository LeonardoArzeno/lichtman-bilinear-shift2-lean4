/-
# Coordenadas relativas de uma aresta e a cota da soma sobre os alvos   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3". Peça do §10 de Lichtman (arXiv 2611.28392, (10.1)): para
  uma base primitiva v = (x, y), a matriz (x x₀; y y₀) de determinante −1 leva o alvo v' às
  coordenadas relativas w = (w₁, w₂), com w₂ = −det(v, v') e x' = x·(w₁ + r_v·w₂). Com isso a soma
  sobre os alvos de uma transição (9.10) fica limitada por uma soma sobre (g', k, w₁) — o primo
  novo, o determinante reduzido e a primeira coordenada relativa.

DEFINIÇÕES
  y0V v      = (y·x₀ − 1)/x  (inteiro; x·y₀ − x₀·y = −1).
  w1R v v'   = x₀·y' − y₀·x';  w2R v v' = y·x' − x·y'  (= −det(v, v')).
  condW v a w₂ w₁ : mdc(w₁, w₂) = 1, a | x·w₁ + x₀·w₂ e 1/16 ≤ w₁ + r_v·w₂ ≤ 16.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado; x ≥ 1, mdc(x, y) = 1)
  * `y0V_spec` : x·y₀ = y·x₀ − 1.
  * `x_rel`, `y_rel` : x' = x·w₁ + x₀·w₂, y' = y·w₁ + y₀·w₂.
  * `w2R_eq` : w₂ = −det(v, v');  `rel_inj` : (w₁, w₂) determina v';
    `gcd_w` : v' primitivo ⟹ mdc(w₁, w₂) = 1;  `tau_rel` : x'/x = w₁ + r_v·w₂.
  * `soma_termoT_le` : para s = (v, t) estado e uma posição l, com d = ∏(t sem l), b = ∏(t em l):
        Σ_{s'} ‖T_l(s, s')‖ ≤ [D ≤ d]·(1/V)·Σ_{g ∈ 𝒜, g_i ∉ t_i} Σ_{|k| ≤ ⌈9Y⌉} ‖H^min(k; a_g, b)‖ ·
            #{w₁ ∈ [−W, 16 + W] : condW v a_g (−d·k) w₁},   W = ⌈18·D·Y⌉.

HIPÓTESES (não provadas aqui)
  * `Dados.Hip` (0 ≤ η ≤ 1), V > 0, Y > 0, D·Y·M > 0: condições de tamanho.

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (6.1)–(6.2) e (9.7).
-/
import H13Conta
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Coordenadas relativas -/

/-- `y₀ = (y·x₀ − 1)/x`. -/
noncomputable def y0V (v : ℕ × ℕ) : ℤ := ((v.2 : ℤ) * x0V v - 1) / v.1

/-- `w₁ = x₀·y' − y₀·x'`. -/
noncomputable def w1R (v v' : ℕ × ℕ) : ℤ := (x0V v : ℤ) * v'.2 - y0V v * v'.1

/-- `w₂ = y·x' − x·y' = −det(v, v')`. -/
def w2R (v v' : ℕ × ℕ) : ℤ := (v.2 : ℤ) * v'.1 - (v.1 : ℤ) * v'.2

section Rel

variable {v : ℕ × ℕ} (hx : 1 ≤ v.1) (hcop : Nat.Coprime v.1 v.2)

include hx hcop in
theorem y0V_spec : (v.1 : ℤ) * y0V v = (v.2 : ℤ) * x0V v - 1 :=
  Int.mul_ediv_cancel' (x0V_inv hx hcop)

include hx hcop in
theorem x_rel (v' : ℕ × ℕ) : (v'.1 : ℤ) = v.1 * w1R v v' + x0V v * w2R v v' := by
  unfold w1R w2R
  linear_combination (v'.1 : ℤ) * y0V_spec hx hcop

include hx hcop in
theorem y_rel (v' : ℕ × ℕ) : (v'.2 : ℤ) = v.2 * w1R v v' + y0V v * w2R v v' := by
  unfold w1R w2R
  linear_combination (v'.2 : ℤ) * y0V_spec hx hcop

theorem w2R_eq (v v' : ℕ × ℕ) : w2R v v' = -detN v v' := by
  unfold w2R detN; ring

include hx hcop in
theorem rel_inj {v₁ v₂ : ℕ × ℕ} (h1 : w1R v v₁ = w1R v v₂) (h2 : w2R v v₁ = w2R v v₂) :
    v₁ = v₂ := by
  have ex : (v₁.1 : ℤ) = v₂.1 := by rw [x_rel hx hcop v₁, x_rel hx hcop v₂, h1, h2]
  have ey : (v₁.2 : ℤ) = v₂.2 := by rw [y_rel hx hcop v₁, y_rel hx hcop v₂, h1, h2]
  exact Prod.ext (by exact_mod_cast ex) (by exact_mod_cast ey)

include hx hcop in
theorem gcd_w {v' : ℕ × ℕ} (hcop' : Nat.Coprime v'.1 v'.2) :
    Int.gcd (w1R v v') (w2R v v') = 1 := by
  obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.mpr hcop'
  apply Int.isCoprime_iff_gcd_eq_one.mp
  refine ⟨α * v.1 + β * v.2, α * x0V v + β * y0V v, ?_⟩
  have e1 := x_rel hx hcop v'
  have e2 := y_rel hx hcop v'
  linear_combination hαβ - α * e1 - β * e2

include hx hcop in
theorem tau_rel (v' : ℕ × ℕ) :
    (v'.1 : ℝ) / v.1 = (w1R v v' : ℝ) + rV v * (w2R v v' : ℝ) := by
  have hx0 : (0 : ℝ) < v.1 := by exact_mod_cast hx
  have e := x_rel hx hcop v'
  have e' : (v'.1 : ℝ) = (v.1 : ℝ) * (w1R v v' : ℝ) + (x0V v : ℝ) * (w2R v v' : ℝ) := by
    exact_mod_cast e
  rw [rV_eq, e']
  field_simp

end Rel

/-- A condição sobre o alvo relativo. -/
def condW (v : ℕ × ℕ) (a : ℕ) (w₂ w₁ : ℤ) : Prop :=
  Int.gcd w₁ w₂ = 1 ∧ (a : ℤ) ∣ (v.1 : ℤ) * w₁ + (x0V v : ℤ) * w₂ ∧
    1 / 16 ≤ (w₁ : ℝ) + rV v * w₂ ∧ (w₁ : ℝ) + rV v * w₂ ≤ 16

/-! ## 2. A soma sobre os alvos de uma transição -/

namespace DadosOp

variable {O : DadosOp}

open Classical in
/-- **Soma sobre os alvos**: Σ_{s'} ‖T_l(s, s')‖ ≤ [D ≤ d]/V·Σ_g Σ_k ‖H^min(k; a_g, b)‖·#{w₁ : condW}. -/
theorem soma_termoT_le {Bb : ℝ} {K Pp : ℕ} (H : O.toDados.Hip Bb K Pp) (hV : 0 < O.V)
    {Dd : ℝ} (hD : 0 < Dd) (hX : 0 < Dd * O.Y * O.M) {s : O.Est} (hs : s ∈ O.estados Dd)
    (l : O.J → Fin (O.nA + 1)) :
    ∑ s' ∈ O.estados Dd, ‖O.termoT Dd l s s'‖
      ≤ (if Dd ≤ (prodTup (dPos s.2 l) : ℝ) then 1 / O.V else 0) *
        ∑ g ∈ (Afam O.α O.x O.J).filter (fun g => ∀ i j, g i ≠ s.2 i j),
          ∑ k ∈ Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉,
          ‖Hmin O.L O.A₀ O.Y k (aProd g) (aProd (bPos s.2 l))‖ *
          (((Finset.Icc (-⌈18 * Dd * O.Y⌉) (16 + ⌈18 * Dd * O.Y⌉)).filter
            (fun w₁ => condW s.1 (aProd g) (-(prodTup (dPos s.2 l) : ℤ) * k) w₁)).card : ℝ) := by
  have hY := H.hY
  set d := prodTup (dPos s.2 l) with hd
  set b := aProd (bPos s.2 l) with hb
  obtain ⟨⟨hxI, hyI, hcop⟩, ht, hdvs⟩ := mem_estados.mp hs
  have hDYM : (0 : ℝ) < Dd * O.Y * O.M := hX
  have hx1 : 1 ≤ s.1.1 := by
    have h1 := (Finset.mem_Icc.mp hxI).1
    have h2 : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr hX))
    omega
  have hxR : Dd * O.Y * O.M ≤ (s.1.1 : ℝ) ∧ (s.1.1 : ℝ) ≤ 16 * Dd * O.Y * O.M := by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hxI
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast h1),
      (by exact_mod_cast h2 : (s.1.1 : ℝ) ≤ ⌊16 * Dd * O.Y * O.M⌋₊).trans
        (Nat.floor_le (by linarith))⟩
  by_cases hDd : Dd ≤ (d : ℝ)
  swap
  · rw [if_neg hDd, zero_mul]
    apply le_of_eq
    refine Finset.sum_eq_zero fun s' _ => ?_
    unfold termoT
    rw [if_neg (fun h => hDd h.2.1), norm_zero]
  rw [if_pos hDd]
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le hD hDd
  set W := ⌈18 * Dd * O.Y⌉ with hW
  set Kset := Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉ with hK
  set Wset := Finset.Icc (-W) (16 + W) with hWs
  set S₁ := (O.estados Dd).filter (fun s' => O.termoT Dd l s s' ≠ 0) with hS₁
  have hsum1 : ∑ s' ∈ O.estados Dd, ‖O.termoT Dd l s s'‖ = ∑ s' ∈ S₁, ‖O.termoT Dd l s s'‖ := by
    rw [hS₁, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s' _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; rw [h, norm_zero]
  rw [hsum1]
  set φ : O.Est → (O.J → ℕ) × (ℤ × ℤ) :=
    fun s' => (bPos s'.2 l, detN s.1 s'.1 / (d : ℤ), w1R s.1 s'.1) with hφ
  set G : (O.J → ℕ) × (ℤ × ℤ) → ℝ :=
    fun y => 1 / O.V * ‖Hmin O.L O.A₀ O.Y y.2.1 (aProd y.1) b‖ with hG
  set T := ((Afam O.α O.x O.J).filter (fun g => ∀ i j, g i ≠ s.2 i j) ×ˢ (Kset ×ˢ Wset)).filter
    (fun y => condW s.1 (aProd y.1) (-(d : ℤ) * y.2.1) y.2.2) with hT
  -- fatos sobre os alvos que contribuem
  have hfacts : ∀ s' ∈ S₁, compat l s.2 s'.2 ∧ (d : ℝ) < 2 * Dd ∧
      Hmin O.L O.A₀ O.Y (detN s.1 s'.1 / (d : ℤ)) (aProd (bPos s'.2 l)) b ≠ 0 := by
    intro s' hs'
    have hne := (Finset.mem_filter.mp hs').2
    unfold termoT at hne
    by_cases hc : compat l s.2 s'.2 ∧ Dd ≤ (prodTup (dPos s.2 l) : ℝ) ∧
        (prodTup (dPos s.2 l) : ℝ) < 2 * Dd
    · rw [if_pos hc] at hne
      exact ⟨hc.1, hc.2.2, right_ne_zero_of_mul hne⟩
    · rw [if_neg hc] at hne; exact absurd rfl hne
  -- cota pontual
  have hpont : ∀ s' ∈ S₁, ‖O.termoT Dd l s s'‖ ≤ G (φ s') := by
    intro s' hs'
    obtain ⟨hc, hd2, -⟩ := hfacts s' hs'
    unfold termoT
    rw [if_pos ⟨hc, hDd, hd2⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp only [hG, hφ]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold pesoT
    have he1 := H.hη0 ((aProd (bPos s'.2 l) : ℝ) / O.Y)
    have he2 := H.hη1 ((aProd (bPos s'.2 l) : ℝ) / O.Y)
    have he3 := H.hη0 ((aProd (bPos s.2 l) : ℝ) / O.Y)
    have he4 := H.hη1 ((aProd (bPos s.2 l) : ℝ) / O.Y)
    have hq : Dd / (d : ℝ) ≤ 1 := (div_le_one hd0).mpr hDd
    have hq0 : 0 ≤ Dd / (d : ℝ) := by positivity
    rw [abs_of_nonneg (by positivity)]
    calc Dd / (d : ℝ) / O.V * O.η ((aProd (bPos s'.2 l) : ℝ) / O.Y) *
          O.η ((aProd (bPos s.2 l) : ℝ) / O.Y)
        ≤ 1 / O.V * 1 * 1 := by
          have : Dd / (d : ℝ) / O.V ≤ 1 / O.V := div_le_div_of_nonneg_right hq hV.le
          have h0 : 0 ≤ Dd / (d : ℝ) / O.V := by positivity
          calc Dd / (d : ℝ) / O.V * O.η ((aProd (bPos s'.2 l) : ℝ) / O.Y) *
                O.η ((aProd (bPos s.2 l) : ℝ) / O.Y)
              ≤ Dd / (d : ℝ) / O.V * 1 * 1 := by gcongr
            _ ≤ 1 / O.V * 1 * 1 := by gcongr
      _ = 1 / O.V := by ring
  -- φ leva S₁ em T
  have hmaps : ∀ s' ∈ S₁, φ s' ∈ T := by
    intro s' hs'
    obtain ⟨hc, hd2, hH⟩ := hfacts s' hs'
    have hs'E := (Finset.mem_filter.mp hs').1
    obtain ⟨⟨hxI', hyI', hcop'⟩, ht', hdvs'⟩ := mem_estados.mp hs'E
    have hdiv : (d : ℤ) ∣ detN s.1 s'.1 := dvd_detN hs hs'E hc.1
    set k := detN s.1 s'.1 / (d : ℤ) with hk
    have hdk : detN s.1 s'.1 = (d : ℤ) * k := (Int.mul_ediv_cancel' hdiv).symm
    have hw2 : w2R s.1 s'.1 = -(d : ℤ) * k := by rw [w2R_eq, hdk]; ring
    have hk9 : |(k : ℝ)| < 9 * O.Y := abs_lt_de_Hmin hY hH
    have hkK : k ∈ Kset := by
      rw [hK, Finset.mem_Icc]
      have h1 := Int.le_ceil (9 * O.Y)
      have h2 : (k : ℝ) < 9 * O.Y := lt_of_le_of_lt (le_abs_self _) hk9
      have h3 : -(9 * O.Y) < (k : ℝ) := by
        have := neg_abs_le (k : ℝ); linarith
      constructor
      · have : (-(⌈9 * O.Y⌉ : ℤ) : ℝ) ≤ k := by push_cast; linarith
        exact_mod_cast this
      · have : (k : ℝ) ≤ (⌈9 * O.Y⌉ : ℝ) := by linarith
        exact_mod_cast this
    -- τ
    have hxR' : Dd * O.Y * O.M ≤ (s'.1.1 : ℝ) ∧ (s'.1.1 : ℝ) ≤ 16 * Dd * O.Y * O.M := by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hxI'
      exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast h1),
        (by exact_mod_cast h2 : (s'.1.1 : ℝ) ≤ ⌊16 * Dd * O.Y * O.M⌋₊).trans
          (Nat.floor_le (by linarith))⟩
    have hx0 : (0 : ℝ) < s.1.1 := by exact_mod_cast hx1
    have htau := tau_rel hx1 hcop s'.1
    have hτ1 : 1 / 16 ≤ (w1R s.1 s'.1 : ℝ) + rV s.1 * (w2R s.1 s'.1 : ℝ) := by
      rw [← htau, le_div_iff₀ hx0]; nlinarith [hxR.2, hxR'.1]
    have hτ2 : (w1R s.1 s'.1 : ℝ) + rV s.1 * (w2R s.1 s'.1 : ℝ) ≤ 16 := by
      rw [← htau, div_le_iff₀ hx0]; nlinarith [hxR.1, hxR'.2]
    -- |w₂| ≤ W
    have hw2W : |(w2R s.1 s'.1 : ℝ)| ≤ W := by
      have e : (w2R s.1 s'.1 : ℝ) = -(d : ℝ) * k := by rw [hw2]; push_cast; ring
      rw [e, abs_mul, abs_neg, abs_of_pos hd0]
      have h1 : (d : ℝ) * |(k : ℝ)| ≤ 2 * Dd * (9 * O.Y) :=
        mul_le_mul hd2.le hk9.le (abs_nonneg _) (by linarith)
      have h2 : (18 * Dd * O.Y : ℝ) ≤ W := Int.le_ceil _
      nlinarith
    have hr0 := rV_nonneg s.1
    have hr1 := rV_le_one s.1
    have hrw : |rV s.1 * (w2R s.1 s'.1 : ℝ)| ≤ W := by
      rw [abs_mul, abs_of_nonneg hr0]
      calc rV s.1 * |(w2R s.1 s'.1 : ℝ)| ≤ 1 * W :=
            mul_le_mul hr1 hw2W (abs_nonneg _) zero_le_one
        _ = W := one_mul _
    have hwW : w1R s.1 s'.1 ∈ Wset := by
      rw [hWs, Finset.mem_Icc]
      have h1 := neg_abs_le (rV s.1 * (w2R s.1 s'.1 : ℝ))
      have h2 := le_abs_self (rV s.1 * (w2R s.1 s'.1 : ℝ))
      constructor
      · have : (-(W : ℝ)) - 1 < (w1R s.1 s'.1 : ℝ) := by linarith
        have : -W - 1 < w1R s.1 s'.1 := by exact_mod_cast this
        omega
      · have : (w1R s.1 s'.1 : ℝ) ≤ 16 + W := by linarith
        exact_mod_cast this
    -- a linha
    have hline : (aProd (bPos s'.2 l) : ℤ) ∣ (s.1.1 : ℤ) * w1R s.1 s'.1 + (x0V s.1 : ℤ) * w2R s.1 s'.1 := by
      rw [← x_rel hx1 hcop s'.1]
      have h1 : aProd (bPos s'.2 l) ∣ prodTup s'.2 := Dvd.intro _ (prodTup_split s'.2 l).symm
      exact_mod_cast h1.trans hdvs'
    have hgcd := gcd_w hx1 hcop hcop'
    rw [hw2] at hgcd hline hτ1 hτ2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨bPos_mem_Afam ht' l, fun i j => hc.2 i j⟩, Finset.mem_product.mpr ⟨hkK, hwW⟩⟩, ?_⟩
    refine ⟨hgcd, hline, ?_, ?_⟩
    · push_cast at hτ1 ⊢; exact hτ1
    · push_cast at hτ2 ⊢; exact hτ2
  -- φ é injetiva em S₁
  have hinj : Set.InjOn φ ↑S₁ := by
    intro s₁ hs₁ s₂ hs₂ h
    have hs₁' : s₁ ∈ S₁ := hs₁
    have hs₂' : s₂ ∈ S₁ := hs₂
    obtain ⟨hc₁, -, -⟩ := hfacts s₁ hs₁'
    obtain ⟨hc₂, -, -⟩ := hfacts s₂ hs₂'
    have hE₁ := (Finset.mem_filter.mp hs₁').1
    have hE₂ := (Finset.mem_filter.mp hs₂').1
    simp only [hφ, Prod.mk.injEq] at h
    obtain ⟨hb12, hk12, hw12⟩ := h
    have ht12 : s₁.2 = s₂.2 := by
      rw [← ins_bPos_dPos s₁.2 l, ← ins_bPos_dPos s₂.2 l, hb12, hc₁.1, hc₂.1]
    have hdet : detN s.1 s₁.1 = detN s.1 s₂.1 := by
      rw [(Int.mul_ediv_cancel' (dvd_detN hs hE₁ hc₁.1)).symm,
        (Int.mul_ediv_cancel' (dvd_detN hs hE₂ hc₂.1)).symm, hk12]
    have hv12 : s₁.1 = s₂.1 :=
      rel_inj hx1 hcop hw12 (by rw [w2R_eq, w2R_eq, hdet])
    exact Prod.ext hv12 ht12
  -- juntando
  have hG0 : ∀ y, 0 ≤ G y := fun y => by simp only [hG]; positivity
  calc ∑ s' ∈ S₁, ‖O.termoT Dd l s s'‖
      ≤ ∑ s' ∈ S₁, G (φ s') := Finset.sum_le_sum hpont
    _ = ∑ y ∈ S₁.image φ, G y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ T, G y := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hG0 y
        intro y hy
        obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hy
        exact hmaps s' hs'
    _ = 1 / O.V * ∑ g ∈ (Afam O.α O.x O.J).filter (fun g => ∀ i j, g i ≠ s.2 i j), ∑ k ∈ Kset,
          ‖Hmin O.L O.A₀ O.Y k (aProd g) b‖ *
          ((Wset.filter (fun w₁ => condW s.1 (aProd g) (-(d : ℤ) * k) w₁)).card : ℝ) := by
        rw [hT, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter]
        dsimp only
        simp only [hG]
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.gcd_w
#print axioms H1Lichtman.tau_rel
#print axioms H1Lichtman.DadosOp.soma_termoT_le
