/-
# A parte menor numa escala fixa   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Montagem assintótica: para x e Y = 2^j
  fixos (Y na faixa e^{L^α}/4 < Y ≤ e^{2L^β} de `escala_de_Smin`), a Prop. 9.1 (`prop91_h96`) com
  todas as escolhas de parâmetros do regime dá ‖SminPrim‖ ≤ M·N·Y·L^{−A}.

DEFINIÇÕES
  * nenhuma nova (as escolhas estão em H13Regime).

O QUE ESTÁ PROVADO (com as hipóteses escritas no enunciado)
  * `menores_escala` : se η é partição da unidade, vale o Lema A.1 de Lü–Wang–Wu com constante
        C₁ ≥ 0, A₀ > 0, A₁ ≥ 0, c₂ ≥ 0, 0 < δ' ≤ δ, k ≥ 1, x ≥ e, valem as desigualdades
        `Regime α β ζ δ' C A A₀ A₁ c₂ jj γ₀ C₁ k (ln x)`, J (|J| = k, J ⊆ [1, nB], folga ≥ 3),
        M, N ≥ x^δ, x/4 ≤ MN ≤ 3x, caixas diádicas, |b| ≤ (ln x)^C e e^{(ln x)^α}/4 < 2^j ≤ e^{2(ln x)^β},
        então ‖SminPrim‖ ≤ M·N·2^j·(ln x)^{−A}.

HIPÓTESES (não provadas aqui)
  * `LemaA1 C₁` : Lema A.1 de Lü–Wang–Wu (hipótese própria, H13LemaA1).
  * `Regime …` : desigualdades em L = ln x (verificadas para L grande no arquivo seguinte).

DE ONDE VÊM AS HIPÓTESES
  * Lü–Wang–Wu, Apêndice A; Lichtman (arXiv 2611.28392) §§9–11, regime (3.1).
-/
import H13Regime
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

set_option maxHeartbeats 1000000 in
/-- **A parte menor numa escala fixa** (x, Y = 2^j fixos, com Y na faixa de `escala_de_Smin`):
sob o Lema A.1 de Lü–Wang–Wu e as desigualdades do regime em L = ln x,
`‖SminPrim‖ ≤ M·N·Y·L^{−A}`. -/
theorem menores_escala {α β ζ δ δ' C A A₀ A₁ c₂ jj γ₀ C₁ : ℝ} {k : ℕ} {η : ℝ → ℝ}
    (hη : ParticaoUnidade η) (hA1 : LemaA1 C₁) (hC₁ : 0 ≤ C₁) (hA₀ : 0 < A₀) (hA₁ : 0 ≤ A₁)
    (hc₂ : 0 ≤ c₂) (hδ' : 0 < δ') (hδδ : δ' ≤ δ) (hk : 1 ≤ k)
    {x : ℝ} (hx : Real.exp 1 ≤ x) (hRg : Regime α β ζ δ' C A A₀ A₁ c₂ jj γ₀ C₁ k (Real.log x))
    {J : Finset ℕ} (hJk : J.card = k) (hJB : J ⊆ Finset.Icc 1 (nB α β x))
    (hJgap : ∀ i ∈ J, ∀ j ∈ J, i < j → i + 3 ≤ j)
    {M N : ℝ} (hM : x ^ δ ≤ M) (hN : x ^ δ ≤ N) (hMN1 : x / 4 ≤ M * N) (hMN2 : M * N ≤ 3 * x)
    {u₁ v₁ u₂ v₂ : ℕ} (hbx1 : ∀ m ∈ Finset.Ioc u₁ v₁, M < m ∧ (m : ℝ) ≤ 2 * M)
    (hbx2 : ∀ n ∈ Finset.Ioc u₂ v₂, N < n ∧ (n : ℝ) ≤ 2 * N)
    {b : ℕ → ℝ} (hb : ∀ n, |b n| ≤ (Real.log x) ^ C) {j : ℤ}
    (hY1 : Real.exp ((Real.log x) ^ α) / 4 < (2 : ℝ) ^ j)
    (hY2 : (2 : ℝ) ^ j ≤ Real.exp (2 * (Real.log x) ^ β)) :
    ‖(Dados.mk α ζ x η J u₁ v₁ u₂ v₂ b ((2 : ℝ) ^ j) (Real.log x) A₀).SminPrim‖
      ≤ (M * N) * (2 : ℝ) ^ j * (Real.log x) ^ (-A) := by
  have hL13 : 13 ≤ Real.log x := hRg.L13
  have hLa : 100 ≤ (Real.log x) ^ α := hRg.La
  have hz : 9 * Real.exp (2 * (Real.log x) ^ β) ≤ Real.exp ((Real.log x) ^ ζ) := hRg.z
  set L := Real.log x with hLdef
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  set Y : ℝ := (2 : ℝ) ^ j with hYdef
  have hY : 0 < Y := zpow_pos (by norm_num) j
  set D : Dados := Dados.mk α ζ x η J u₁ v₁ u₂ v₂ b Y L A₀ with hD
  set O : DadosOp := DadosOp.mk D (Rg.nA jj L) M N with hO
  have hM0 : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 δ) hM
  have hN0 : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 δ) hN
  have hLa0 : 0 ≤ L ^ α := Real.rpow_nonneg hL0.le α
  have hlamj : ∀ i ∈ J, L ^ α ≤ lam α x i := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (hJB hi)).1
    unfold lam
    have : (1 : ℝ) ≤ 2 ^ (i - 1) := one_le_pow₀ (by norm_num)
    rw [← hLdef]; exact le_mul_of_one_le_left hLa0 this
  have hl100 : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i := fun i hi => le_trans hLa (hlamj i hi)
  have hS : ∑ i ∈ O.J, lam O.α O.x i ≤ L ^ β := soma_lam_le hx hJB
  obtain ⟨hY1', hY02, hY05, hYinv, hY15'⟩ := Y_fatos (La := L ^ α) (S := L ^ β) (by linarith) hY1 hY2
  have hV : ∀ i ∈ O.J, 0 < O.Vi i := fun i hi => Vi_pos' (hl100 i hi)
  -- Hip
  set K := ⌊4 * M * N⌋₊ with hKdef
  set Pp := ⌊Real.exp (L ^ α)⌋₊ with hPpdef
  have hPp1 : 1 ≤ Pp := Nat.le_floor (by
    push_cast; have := Real.add_one_le_exp (L ^ α); linarith)
  have hcx : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Finset.Icc 1 K := by
    intro P hP
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hP
    obtain ⟨hm1, hm2⟩ := hbx1 P.1 h1
    obtain ⟨hn1, hn2⟩ := hbx2 P.2 h2
    have hP1 : 1 ≤ P.1 := by
      have : (0 : ℝ) < P.1 := lt_trans hM0 hm1
      exact_mod_cast this
    have hP2 : 1 ≤ P.2 := by
      have : (0 : ℝ) < P.2 := lt_trans hN0 hn1
      exact_mod_cast this
    refine Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    apply Nat.le_floor
    push_cast
    calc (P.1 : ℝ) * P.2 ≤ (2 * M) * (2 * N) :=
          mul_le_mul hm2 hn2 (Nat.cast_nonneg _) (by linarith)
      _ = 4 * M * N := by ring
  have H : O.toDados.Hip (L ^ C) K Pp := {
    hx := by show 1 ≤ x; linarith [Real.add_one_le_exp (1 : ℝ)]
    hJne := Finset.card_pos.mp (by show 0 < J.card; omega)
    hJ1 := fun i hi => (Finset.mem_Icc.mp (hJB hi)).1
    hlam := fun i hi => le_trans (by have := Real.log_two_lt_d9; linarith) (hlamj i hi)
    hY := hY
    hη0 := hη.1
    hη1 := eta_le_um hη
    hηs := hη.2.1
    hBb := Real.rpow_nonneg hL0.le C
    hb := hb
    hcx := hcx
    hPp := hPp1
    hprim := by
      intro p hp
      unfold primosAtivos at hp
      obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
      have h1 := (mem_Pint.mp hpi).2.1
      have h2 : Real.exp (L ^ α) ≤ Real.exp (lam α x i) := Real.exp_le_exp.mpr (hlamj i hi)
      have h3 : (Pp : ℝ) ≤ Real.exp (L ^ α) := Nat.floor_le (Real.exp_pos _).le
      have : (Pp : ℝ) < p := by linarith
      exact_mod_cast this
    hL := hL1
    hA₀ := hA₀ }
  have HC : O.HipCaixa := {
    hY := hY
    hM := hM0
    hN := hN0
    hV := (V_pos' hl100).ne'
    hηs := hη.2.1
    hm := hbx1
    hn := hbx2 }
  have hlS : ∀ i ∈ O.J, lam O.α O.x i ≤ L ^ β := fun i hi => lam_le_S H.hx hS hi
  have HS : O.HipSup := {
    hx := H.hx
    hJ1 := H.hJ1
    hJne := H.hJne
    hYz := by
      show 9 * Y ≤ zz ζ x
      unfold zz
      calc 9 * Y ≤ 9 * Real.exp (2 * L ^ β) := by linarith
        _ ≤ Real.exp (L ^ ζ) := hz
    hPz := by
      intro i hi p hp
      unfold zz
      have := p_le_S H.hx hS hi hp
      have h9 : Real.exp (2 * L ^ β) ≤ 9 * Real.exp (2 * L ^ β) := by
        have := Real.exp_pos (2 * L ^ β); linarith
      exact this.trans (h9.trans hz) }
  -- ===== parâmetros =====
  have hk' : O.J.card = k := hJk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set nA := Rg.nA jj L with hnAd
  set R := Rg.R L with hRd
  set r₀ := Rg.r0 α L with hr0d
  set κ := Rg.κ δ' L with hκd
  set G := Rg.G γ₀ L with hGd
  set E := Rg.E β jj k L with hEd
  set B : ℕ := 2 * R * k with hBd
  have hR1 : 1 ≤ R := hRg.R1
  have hr0R : r₀ ≤ R := by have := hRg.r2; omega
  have hκ1 : 1 ≤ κ := by
    rw [hκd]; unfold Rg.κ; exact Real.one_le_exp (by positivity)
  have hκ0 : 0 < κ := by linarith
  have hG1 : 1 ≤ G := by
    rw [hGd]; unfold Rg.G; exact Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have hG0 : 0 ≤ G := by linarith
  have hLb0 : 0 ≤ L ^ β := Real.rpow_nonneg hL0.le β
  have hP0 : (0 : ℝ) ≤ Real.exp (2 * L ^ β) := (Real.exp_pos _).le
  -- M, N ≥ e^{δ'L} ≥ 2
  have hxd : Real.exp (δ' * L) ≤ x ^ δ := by
    rw [Real.rpow_def_of_pos hx0, ← hLdef]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hδδ hL0.le
    linarith
  have h2d : (2 : ℝ) ≤ Real.exp (δ' * L) := by
    have := hRg.N2
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (δ' * L) := Real.exp_le_exp.mpr this
  have hM2 : 2 ≤ M := by linarith
  have hN2 : 2 ≤ N := by linarith
  have hYgt : 1 < Y := by
    have h100 := Real.add_one_le_exp (L ^ α)
    linarith
  have hYM : 2 ≤ O.Y * O.M := by
    show 2 ≤ Y * M
    exact hM2.trans (le_mul_of_one_le_left hM0.le hY1')
  have hMN0 : 0 < M * N := by positivity
  have hMN1' : 1 ≤ M * N := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  -- κ e as escalas: min(2^eYM, N)^{−1/100} ≤ κ^{−2}
  have hμ : ∀ e : ℕ, (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-(1 / 100 : ℝ)) ≤ (κ ^ 2)⁻¹ := by
    intro e
    have h2e : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    have hmin : Real.exp (δ' * L) ≤ min ((2 : ℝ) ^ e * O.Y * O.M) O.N := by
      apply le_min
      · show Real.exp (δ' * L) ≤ (2 : ℝ) ^ e * Y * M
        have h1 : (1 : ℝ) ≤ 2 ^ e * Y := one_le_mul_of_one_le_of_one_le h2e hY1'
        have : M ≤ (2 : ℝ) ^ e * Y * M := le_mul_of_one_le_left hM0.le h1
        linarith
      · show Real.exp (δ' * L) ≤ N; linarith
    calc (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-(1 / 100 : ℝ))
        ≤ (Real.exp (δ' * L)) ^ (-(1 / 100 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hmin (by norm_num)
      _ = (κ ^ 2)⁻¹ := by
          rw [hκd]; unfold Rg.κ
          rw [← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_neg]
          congr 1; push_cast; ring
  -- 2^e ≤ 2^E
  have h2E : ∀ e ∈ Finset.range E, (2 : ℝ) ^ e ≤ 2 ^ E := fun e he =>
    pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp he).le
  have hE0 : (0 : ℝ) ≤ 2 ^ E := by positivity
  -- ===== hipóteses da Prop. 9.1 =====
  have hm0 : (0 : ℝ) ≤ 3 * Real.exp (-(L ^ α)) := by positivity
  have hm : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.wP i p ≤ 3 * Real.exp (-(L ^ α)) :=
    fun i hi p hp => wP_le (hl100 i hi) (hlamj i hi) hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hΩ0 : 0 ≤ (4 * L ^ β + 2 * Real.log (2 * N)) / Real.log 2 := by positivity
  have hΩ := fun (f : O.J → ℕ) (hf : f ∈ Afam O.α O.x O.J) (g : O.J → ℕ) (hg : g ∈ Afam O.α O.x O.J)
      (P : ℕ × ℕ) (hP : P ∈ O.caixa) (P' : ℕ × ℕ) (hP' : P' ∈ O.caixa) =>
    omega_le H.hx hS hN0 hbx2 hf hg hP hP'
  have hE : ∀ dt ∈ O.Tup O.nA, prodTup dt < 2 ^ E := by
    intro dt hdt
    have := E_ok H.hx hS hdt
    rw [hk'] at this
    rw [hEd]; unfold Rg.E; exact this
  set Q₀ : ℕ := ⌈(K : ℝ) ^ (3 / 4 : ℝ)⌉₊ with hQ₀d
  have hQ₀ : K ^ 3 ≤ Q₀ ^ 4 := by
    have h1 : (K : ℝ) ^ (3 / 4 : ℝ) ≤ Q₀ := Nat.le_ceil _
    have h2 : ((K : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (K : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have h3 : ((K : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) ≤ (Q₀ : ℝ) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 4
    rw [h2] at h3
    exact_mod_cast h3
  have hδ₁ : O.Y ^ (-(7 / 10 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hYgt (by norm_num)
  have hδ₂ : ∀ I ∈ O.J.powerset, I.Nonempty → 100 * Real.exp (-lam O.α O.x (I.sup id)) < 1 := by
    intro I hI hIne
    have hIJ : I ⊆ O.J := Finset.mem_powerset.mp hI
    have hl := hl100 _ (hIJ (sup_mem_I hIne))
    have h1 : Real.exp (-lam O.α O.x (I.sup id)) ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
    have h2 : 100 * Real.exp (-100) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      have := Real.add_one_le_exp (100 : ℝ); linarith
    linarith
  -- εb
  set εb := 4 * ((O.nA + 1 : ℕ) : ℝ) ^ O.J.card * O.Y ^ (-(1 / 2 : ℝ))
      + 2 ^ O.J.card * (400 * ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) *
        Real.exp (-(5 / 28) * (Real.log O.x) ^ O.α)) with hεbd
  have hεb0 : 0 ≤ εb := by
    have : 0 ≤ O.Y ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hY.le _
    positivity
  have hεb : ∀ t ∈ O.Tup (O.nA + 1), O.len1 t + O.len2 t ≤ εb :=
    fun t ht => cota_917 hY hV hJgap H.hJ1 H.hx ht
  -- Nb
  set Nb := ((O.nA + 1 : ℕ) : ℝ) ^ O.J.card * (O.Y ^ (1 / 5 : ℝ) *
      (O.Y ^ (1 / 5 : ℝ) * Real.exp (2 * L ^ β) ^ (O.J.card * O.nA) + 1)) +
      2 ^ O.J.card * (Real.exp (L ^ β / 4) * (((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) *
      Real.exp (2 * L ^ β) ^ 2 *
        (2 * (Real.exp (2 * L ^ β) ^ (O.J.card * O.nA) * Real.exp (2 * L ^ β)) * Real.exp (2 * L ^ β) + 1)))
    with hNbd
  have hY15 : 0 ≤ O.Y ^ (1 / 5 : ℝ) := Real.rpow_nonneg hY.le _
  have hNb0 : 0 ≤ Nb := by positivity
  have hNb : ∀ t ∈ O.Tup (O.nA + 1), O.num1 t + O.num2 t ≤ Nb :=
    fun t ht => add_le_add (num1_le H.hx hS hY ht) (num2_le hV hJgap H.hJ1 H.hx hS ht)
  -- Sb
  set Sb := Real.exp (2 * L ^ β) ^ (O.J.card * (O.nA + 1)) * Real.exp (2 * L ^ β) with hSbd
  have hSb0 : 0 ≤ Sb := by positivity
  have hSb : ∀ t ∈ O.Tup (O.nA + 1), ∀ g ∈ Afam O.α O.x O.J, (prodTup t : ℝ) * aProd g ≤ Sb :=
    fun t ht g hg => Sb_le H.hx hS ht hg
  -- Hs
  have hLA3 : 0 ≤ L ^ (3 * A₀) := Real.rpow_nonneg hL0.le _
  have hHs0 : (0 : ℝ) ≤ 337 * L ^ (3 * A₀) := by positivity
  have hHs : ∀ g ∈ Afam O.α O.x O.J, ∀ b' : ℕ,
      ∑ k ∈ Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉, ‖Hmin O.L O.A₀ O.Y k (aProd g) b'‖ ≤ 337 * L ^ (3 * A₀) :=
    fun g _ b' => (soma_Hmin_le hL1 hA₀ hY _ _ _).trans (Hs_le (O := O) hL1 hA₀.le hY1')
  -- R, B, Kc, Nt, Ξ, Pmin, Λ, Δ
  have hB : 2 * R * O.J.card ≤ B := by rw [hk']
  set Kc := ⌈κ⌉₊ with hKcd
  have hKc : 0 < Kc := Nat.ceil_pos.mpr hκ0
  have hKc1 : κ ≤ (Kc : ℝ) := Nat.le_ceil κ
  have hKc2 : (Kc : ℝ) ≤ 2 * κ := by
    have := Nat.ceil_lt_add_one hκ0.le; linarith
  have hLA : 0 < L ^ A₀ := Real.rpow_pos_of_pos hL0 _
  have hLA1 : 1 ≤ L ^ A₀ := Real.one_le_rpow hL1 hA₀.le
  set Nt := ⌈Y / L ^ A₀⌉₊ with hNtd
  have hNt : 1 ≤ Nt := Nat.one_le_iff_ne_zero.mpr (by
    rw [hNtd]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have hNtY : (Nt : ℝ) ≤ Y / L ^ A₀ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hδr : 1 / ((Nt : ℝ) + 1) + L ^ A₀ / O.Y ≤ raio O.L O.A₀ O.Y := by
    show 1 / ((Nt : ℝ) + 1) + L ^ A₀ / Y ≤ 2 * L ^ A₀ / Y
    have h1 : Y / L ^ A₀ ≤ Nt := Nat.le_ceil _
    have h2 : 1 / ((Nt : ℝ) + 1) ≤ L ^ A₀ / Y := by
      rw [div_le_div_iff₀ (by positivity) hY]
      have : Y ≤ L ^ A₀ * Nt := by rwa [div_le_iff₀ hLA, mul_comm] at h1
      rw [mul_add, mul_one, one_mul]; linarith
    have : 2 * L ^ A₀ / Y = L ^ A₀ / Y + L ^ A₀ / Y := by ring
    linarith
  have hPmin : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, Real.exp (L ^ α) ≤ (p : ℝ) := fun i hi p hp =>
    (Real.exp_le_exp.mpr (hlamj i hi)).trans (mem_Pint.mp hp).2.1.le
  have hΛ : 1 ≤ L ^ α := by linarith
  have hΔ0 : (0 : ℝ) ≤ 3 * O.J.card * Real.exp (-(L ^ α)) := by positivity
  have hΔ : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.nuP p ≤ 3 * O.J.card * Real.exp (-(L ^ α)) :=
    fun i _ p _ => nuP_le hl100 hlamj p
  -- ===== a Prop. 9.1 =====
  have h91 := prop91_h96 (O := O) H HC HS hV hm0 hm hΩ0 hΩ hE Q₀ hQ₀ hA1 hC₁ hYM hN2 hδ₁ hδ₂
    hεb0 hNb0 hSb0 hHs0 hεb hNb hSb hHs hR1 hB hY1' hKc hNt hLA hδr (Real.exp_pos _) hPmin hΛ hlamj
    hΔ0 hΔ r₀ hr0R hLb0 hlS
  -- ===== fatos para o fecho =====
  have hV1 : O.V ≤ 1 := (V_cotas hl100).2
  have hV0 : 0 < O.V := V_pos' hl100
  have hVlow : ((1 : ℝ) / 3) ^ O.J.card ≤ O.V := (V_cotas hl100).1
  have hVinv : 1 / O.V ≤ G := by
    rw [div_le_iff₀ hV0]
    have h3 : (3 : ℝ) ^ O.J.card * ((1 : ℝ) / 3) ^ O.J.card = 1 := by rw [← mul_pow]; norm_num
    have hg := hRg.gV
    rw [← hk'] at hg
    have : (3 : ℝ) ^ O.J.card * ((1 : ℝ) / 3) ^ O.J.card ≤ G * O.V :=
      mul_le_mul hg hVlow (by positivity) hG0
    linarith
  have hκV : (O.V ^ (O.nA + 1))⁻¹ ≤ G := by
    have hg := hRg.gκV
    rw [← hk'] at hg
    have hpos : 0 < O.V ^ (O.nA + 1) := pow_pos hV0 _
    rw [inv_le_comm₀ hpos (by linarith)]
    have h1 : ((1 : ℝ) / 3) ^ (O.J.card * (O.nA + 1)) ≤ O.V ^ (O.nA + 1) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hVlow _
    have h2 : G⁻¹ ≤ ((1 : ℝ) / 3) ^ (O.J.card * (O.nA + 1)) := by
      rw [div_pow, one_pow, one_div]
      exact inv_anti₀ (by positivity) hg
    linarith
  -- ===== ε e Γ =====
  set ε := L ^ (-(4 * A₁ + 8)) with hεd
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hL0.le _
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hCb : Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ Nt (L ^ A₀) / O.Y ≤ Rg.CB α β A₀ L := by
    have hℓ : 1 + Real.log Nt ≤ 2 + 2 * L ^ β := by
      have hNt0 : (0 : ℝ) < Nt := by exact_mod_cast hNt
      have h1 : (Nt : ℝ) ≤ 2 * Real.exp (2 * L ^ β) := by
        have : Y / L ^ A₀ ≤ Y := div_le_self hY.le hLA1
        linarith
      have h2 : Real.log Nt ≤ Real.log 2 + 2 * L ^ β := by
        calc Real.log Nt ≤ Real.log (2 * Real.exp (2 * L ^ β)) := Real.log_le_log hNt0 h1
          _ = Real.log 2 + 2 * L ^ β := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have := Real.log_two_lt_d9
      linarith
    have hν : (Nt : ℝ) / Y ≤ L ^ (-A₀) + 4 * Real.exp (-(L ^ α)) := by
      have h1 : (Nt : ℝ) / Y ≤ (Y / L ^ A₀ + 1) / Y := div_le_div_of_nonneg_right hNtY hY.le
      have h2 : (Y / L ^ A₀ + 1) / Y = 1 / L ^ A₀ + 1 / Y := by field_simp
      have h3 : 1 / L ^ A₀ = L ^ (-A₀) := by rw [Real.rpow_neg hL0.le, one_div]
      linarith
    have hq : 1 / ((⌊O.L ^ O.A₀⌋₊ : ℝ) + 1) ≤ L ^ (-A₀) := by
      have h1 : L ^ A₀ ≤ (⌊L ^ A₀⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      rw [Real.rpow_neg hL0.le, ← one_div]
      exact one_div_le_one_div_of_le hLA h1
    have h := Cbloco_div_le' (c := 2816) (by norm_num) hY1' (Q := ⌊O.L ^ O.A₀⌋₊) hNt hLA hℓ hY02 hν hq
    refine h.trans (le_of_eq ?_)
    unfold Rg.CB; ring
  have hMc : (16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y (Real.exp (L ^ α))) ≤
      16 * L ^ (3 * A₀) * (k * (12577 * Real.exp (-(L ^ α)) + 162 * (2 * Real.exp (-(L ^ α / 5))))) := by
    have hc := CntR_le (Pmin := Real.exp (L ^ α)) hY1' (Real.exp_pos _)
    have e1 : (16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y (Real.exp (L ^ α))) =
        16 * L ^ (3 * A₀) * (k * (CntR Y (Real.exp (L ^ α)) / Y)) := by
      show (16 * L ^ (3 * A₀) / Y) * ((J.card : ℝ) * CntR Y (Real.exp (L ^ α))) = _
      rw [hJk]; field_simp
    rw [e1]
    have h08 : Y ^ (0.8 : ℝ) / Y = Y ^ (-(0.2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one Y, ← Real.rpow_add hY]; norm_num
    have h2 : CntR Y (Real.exp (L ^ α)) / Y ≤ 12577 * Real.exp (-(L ^ α)) + 162 * (2 * Real.exp (-(L ^ α / 5))) := by
      calc CntR Y (Real.exp (L ^ α)) / Y ≤ (12577 * Y / Real.exp (L ^ α) + 162 * Y ^ (0.8 : ℝ)) / Y :=
            div_le_div_of_nonneg_right hc hY.le
        _ = 12577 * Real.exp (-(L ^ α)) + 162 * (Y ^ (0.8 : ℝ) / Y) := by
            rw [Real.exp_neg]; field_simp
        _ ≤ 12577 * Real.exp (-(L ^ α)) + 162 * (2 * Real.exp (-(L ^ α / 5))) := by
            rw [h08]; linarith
    have h0 : 0 ≤ 16 * L ^ (3 * A₀) := by positivity
    gcongr
  have hEps : O.rho2T Nt B (L ^ A₀) (L ^ α) (Real.exp (L ^ α)) ≤ ε := by
    have hL1' := hRg.CB
    have hE1 := hRg.E1
    have hB1 := hRg.B1
    have hM1 := hRg.M1
    unfold Rg.E1 at hE1 hB1
    refine rho2T_le_eps hl100 hL1 hA₀.le hY1' hLA (Real.exp_pos _) hCb ?_ ?_ ?_ hMc ?_ hε0
    · rw [hk']; exact hL1'
    · rw [hk']; exact hE1
    · rw [hk']; exact hB1
    · rw [hk']; exact hM1
  have hRc0 : 0 ≤ O.Rcru B := Rcru_nonneg H hV B
  have hCc0 : 0 ≤ O.Ccru B := Ccru_nonneg H hV B
  have hRcL : O.Rcru B ≤ L ^ c₂ := by
    refine (Rcru_le hl100 hL1 hA₀.le hY1' B).trans ?_
    rw [hk']; exact hRg.Rc
  have hRC : O.Rcru B * O.Ccru B ≤ L ^ c₂ := by
    have h1 := Rcru_le hl100 hL1 hA₀.le hY1' B
    have h2 := Ccru_le hl100 hL1 hA₀.le hY1' B
    refine (mul_le_mul h1 h2 hCc0 (by positivity)).trans ?_
    rw [hk']; exact hRg.RC
  have hΓ1 : 1 ≤ L ^ c₂ := Real.one_le_rpow hL1 hc₂
  have hGam : O.rhoc2T Nt B (L ^ A₀) (L ^ α) (Real.exp (L ^ α)) ≤ L ^ c₂ :=
    rhoc2T_le_Gamma hEps hε1 hΓ1 hRC
  have hK01 : 1 ≤ O.K0 := by
    show 1 ≤ O.J.card * (O.nA + 1); rw [hk']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
  have hZL : (((2 * R + 1) * O.K0 : ℕ) : ℝ) ≤ L := by
    show (((2 * R + 1) * (O.J.card * (O.nA + 1)) : ℕ) : ℝ) ≤ L
    rw [hk']; exact hRg.Z
  have hZΔ : (((2 * R + 1) * O.K0 : ℕ) : ℝ) ^ 2 * (3 * O.J.card * Real.exp (-(L ^ α))) ≤
      Real.exp (-(L ^ α / 2)) := by
    show (((2 * R + 1) * (O.J.card * (O.nA + 1)) : ℕ) : ℝ) ^ 2 * (3 * O.J.card * Real.exp (-(L ^ α))) ≤ _
    rw [hk']; exact hRg.ZΔ
  have hMom := O.cotaMomT_L (Nt := Nt) (B := B) (Ξ := L ^ A₀) (Λ := L ^ α) (Pmin := Real.exp (L ^ α))
    (Δ := 3 * O.J.card * Real.exp (-(L ^ α))) hr0R hK01 (L := L) (α := α) (A₁ := A₁) (c₂ := c₂)
    hL1 hR1 hRg.r2 hA₁ hc₂ hRg.cr hRg.r0L hEps le_rfl hε1 hGam hΓ1 hRc0 hRcL le_rfl hΔ0 hZΔ hZL hRg.big
  -- ===== τ =====
  have hW96 : 0 ≤ O.W96 R := by
    unfold W96
    have := HsC_nonneg (O := O) hL1 hY
    have : 0 ≤ ∏ i : O.J, (1 + (((2 * R) * O.J.card : ℕ) : ℝ) / O.Vi i) :=
      Finset.prod_nonneg fun i _ => by have := hV i i.2; positivity
    positivity
  have hW96b : O.W96 R ^ (2 * R) ≤ G := by
    refine le_trans ?_ hRg.gW
    apply pow_le_pow_left₀ hW96
    unfold W96
    have h1 : O.HsC ≤ 337 * L ^ (3 * A₀) := Hs_le (O := O) hL1 hA₀.le hY1'
    have h2 := prod_fator_le hl100 (a := (((2 * R) * O.J.card : ℕ) : ℝ)) (Nat.cast_nonneg _)
    have h0 : 0 ≤ ∏ i : O.J, (1 + (((2 * R) * O.J.card : ℕ) : ℝ) / O.Vi i) :=
      Finset.prod_nonneg fun i _ => by have := hV i i.2; positivity
    have hHsC0 := HsC_nonneg (O := O) hL1 hY
    calc 513 * O.HsC * ∏ i : O.J, (1 + (((2 * R) * O.J.card : ℕ) : ℝ) / O.Vi i)
        ≤ 513 * (337 * L ^ (3 * A₀)) * (1 + 3 * (((2 * R) * O.J.card : ℕ) : ℝ)) ^ O.J.card := by
          gcongr
      _ = 513 * (337 * L ^ (3 * A₀)) * (1 + 3 * (((2 * R) * k : ℕ) : ℝ)) ^ k := by rw [hk']
  have hFc0 : 0 ≤ O.Fc96 (L ^ β) := by unfold Fc96; positivity
  have hQ0' : 0 ≤ O.Q96 (L ^ β) := by unfold Q96; positivity
  have hFcb : O.Fc96 (L ^ β) ≤ Rg.Fcb β jj k L := by
    unfold Fc96 Rg.Fcb
    rw [hk']
    have h := hY15'
    gcongr
  have hQb : O.Q96 (L ^ β) ≤ Rg.Qb β jj k L := by
    unfold Q96 Rg.Qb
    rw [hk']
    have h := hY15'
    gcongr
  have hTau : ∀ e ∈ Finset.range E, (((O.Kp R e : ℕ) : ℝ) + 1) * O.W96 R ^ (2 * R) *
      O.tau0 C₁ e (2 * R) Kc (Real.exp (2 * L ^ β) ^ O.e0 R) ((Real.exp (2 * L ^ β) + 1) ^ O.e0 R)
        (O.Fc96 (L ^ β)) (O.Q96 (L ^ β)) ≤ L ^ (-(2 * R * A₁ : ℝ)) / 3 := by
    intro e he
    have h2e := h2E e he
    have hPP : (Real.exp (2 * L ^ β) ^ O.e0 R) ^ 5 * (Real.exp (2 * L ^ β) + 1) ^ O.e0 R ≤ G := by
      have := hRg.gPP
      show (Real.exp (2 * L ^ β) ^ (O.J.card * (O.nA + 1) + 2 * R * O.J.card)) ^ 5 *
        (Real.exp (2 * L ^ β) + 1) ^ (O.J.card * (O.nA + 1) + 2 * R * O.J.card) ≤ G
      rw [hk']; exact this
    have hW0 : 4608 * ((2 * R : ℕ) : ℝ) * (2 : ℝ) ^ e * O.Y ≤ G := by
      refine le_trans ?_ hRg.gW0
      show 4608 * ((2 * R : ℕ) : ℝ) * (2 : ℝ) ^ e * Y ≤ 4608 * ((2 * R : ℕ) : ℝ) * 2 ^ E * Real.exp (2 * L ^ β)
      gcongr
    have hw : 4608 * ((2 * R : ℕ) : ℝ) * (2 : ℝ) ^ e * O.Y / ((2 : ℝ) ^ e * O.Y * O.M * O.N) ≤
        36864 * R * Real.exp (-L) := by
      show 4608 * ((2 * R : ℕ) : ℝ) * (2 : ℝ) ^ e * Y / ((2 : ℝ) ^ e * Y * M * N) ≤ _
      have h2e0 : (0 : ℝ) < 2 ^ e := by positivity
      have e1 : 4608 * ((2 * R : ℕ) : ℝ) * (2 : ℝ) ^ e * Y / ((2 : ℝ) ^ e * Y * M * N) =
          9216 * R / (M * N) := by push_cast; field_simp; ring
      rw [e1, div_le_iff₀ hMN0]
      have hx' : x = Real.exp L := (Real.exp_log hx0).symm
      have : Real.exp (-L) * x = 1 := by rw [hx', ← Real.exp_add]; simp
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have h1 : 36864 * (R : ℝ) * Real.exp (-L) * (x / 4) = 9216 * R := by
        rw [show 36864 * (R : ℝ) * Real.exp (-L) * (x / 4) = 9216 * R * (Real.exp (-L) * x) by ring,
          this, mul_one]
      have h2 : 36864 * (R : ℝ) * Real.exp (-L) * (x / 4) ≤ 36864 * R * Real.exp (-L) * (M * N) :=
        mul_le_mul_of_nonneg_left hMN1 (by positivity)
      linarith
    have hFQ : (((2 * R : ℕ) : ℝ) + 1) * (2 + 2 * (O.Fc96 (L ^ β) *
        (2 * (2 * O.Q96 (L ^ β) * 1024 + 2 * 100 + 1)))) ≤ G := by
      refine le_trans ?_ hRg.gFQ
      have hX : O.Fc96 (L ^ β) * (2 * (2 * O.Q96 (L ^ β) * 1024 + 2 * 100 + 1)) ≤
          Rg.Fcb β jj k L * (2 * (2 * Rg.Qb β jj k L * 1024 + 2 * 100 + 1)) :=
        mul_le_mul hFcb (by linarith) (by positivity) (le_trans hFc0 hFcb)
      have hR0 : (0 : ℝ) ≤ (((2 * R : ℕ) : ℝ) + 1) := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hR0
    have hKp : ((O.Kp R e : ℕ) : ℝ) + 1 ≤ G := by
      refine le_trans ?_ hRg.gKp
      unfold Kp
      push_cast
      have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 32 * (4608 * ((2 * R : ℕ) : ℝ) * (2 : ℝ) ^ e * O.Y) by
        positivity)
      push_cast at h1
      have h2 : 32 * (4608 * (2 * (R : ℝ)) * (2 : ℝ) ^ e * Y) ≤
          32 * (4608 * (2 * (R : ℝ)) * 2 ^ E * Real.exp (2 * L ^ β)) := by gcongr
      show (⌈32 * (4608 * (2 * (R : ℝ)) * 2 ^ e * Y)⌉₊ : ℝ) + 1 + 1 ≤ _
      linarith
    have h := tau_le (O := O) (C := C₁) hC₁ (e := e) (N₂ := 2 * R) (K := Kc) (by positivity)
      (by positivity) hFc0 hQ0' hY hM0 hN0 hκ0 hKc1 hKc2 hG1 hPP (hμ e) hW0 hw hFQ (by positivity) hKp
      (by positivity) hW96b
    exact h.trans hRg.tau
  -- ===== T1 =====
  have hx' : x = Real.exp L := (Real.exp_log hx0).symm
  have hK4 : (K : ℝ) ≤ 4 * (M * N) := by
    have := Nat.floor_le (show (0 : ℝ) ≤ 4 * M * N by positivity)
    rw [hKdef]; linarith
  have hK2 : (K : ℝ) + 2 ≤ 6 * (M * N) := by linarith
  have hxMN : x ≤ 4 * (M * N) := by linarith
  have hQ₀le : (Q₀ : ℝ) ≤ 8 * (M * N) * Real.exp (-(L / 4)) := by
    have h1 : (Q₀ : ℝ) ≤ (K : ℝ) ^ (3 / 4 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)).le
    have h2 : (K : ℝ) ^ (3 / 4 : ℝ) ≤ (4 * (M * N)) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hK4 (by norm_num)
    have h4MN : 0 < 4 * (M * N) := by positivity
    have h3 : (4 * (M * N)) ^ (3 / 4 : ℝ) = 4 * (M * N) * (4 * (M * N)) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_one_add' h4MN.le (by norm_num)]; norm_num
    have h4 : (4 * (M * N)) ^ (-(1 / 4 : ℝ)) ≤ x ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx0 hxMN (by norm_num)
    have h5 : x ^ (-(1 / 4 : ℝ)) = Real.exp (-(L / 4)) := by
      rw [Real.rpow_def_of_pos hx0, ← hLdef]; ring_nf
    have h6 : 1 ≤ 4 * (M * N) * Real.exp (-(L / 4)) := by
      have : Real.exp L * Real.exp (-(L / 4)) = Real.exp (3 * L / 4) := by
        rw [← Real.exp_add]; ring_nf
      have h7 : 1 ≤ Real.exp (3 * L / 4) := Real.one_le_exp (by positivity)
      have h8 : Real.exp L * Real.exp (-(L / 4)) ≤ 4 * (M * N) * Real.exp (-(L / 4)) :=
        mul_le_mul_of_nonneg_right (hx' ▸ hxMN) (Real.exp_pos _).le
      linarith
    have h9 : (K : ℝ) ^ (3 / 4 : ℝ) ≤ 4 * (M * N) * Real.exp (-(L / 4)) := by
      calc (K : ℝ) ^ (3 / 4 : ℝ) ≤ (4 * (M * N)) ^ (3 / 4 : ℝ) := h2
        _ = 4 * (M * N) * (4 * (M * N)) ^ (-(1 / 4 : ℝ)) := h3
        _ ≤ 4 * (M * N) * x ^ (-(1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h4 h4MN.le
        _ = 4 * (M * N) * Real.exp (-(L / 4)) := by rw [h5]
    linarith
  set q₁ := 8 * Real.exp (2 * L ^ β - L / 4) with hq₁d
  have hq₁0 : 0 ≤ q₁ := by positivity
  have hYQ : Y * Q₀ ≤ M * N * q₁ := by
    have h1 : Y * Q₀ ≤ Real.exp (2 * L ^ β) * (8 * (M * N) * Real.exp (-(L / 4))) :=
      mul_le_mul hY2 hQ₀le (Nat.cast_nonneg _) (Real.exp_pos _).le
    have h2 : Real.exp (2 * L ^ β) * (8 * (M * N) * Real.exp (-(L / 4))) = M * N * q₁ := by
      rw [hq₁d, sub_eq_add_neg, Real.exp_add]; ring
    linarith
  have hlog24 : Real.log 24 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
    have h4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h27 4
    have : (24 : ℝ) < 2.7 ^ 4 := by norm_num
    linarith
  have hlog12 : Real.log 12 < 4 := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 12) (by norm_num : (12 : ℝ) ≤ 24); linarith
  have hlQ : 1 + Real.log Q₀ ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos Q₀ with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
    · have hQpos : (0 : ℝ) < Q₀ := by exact_mod_cast hpos
      have h1 : (Q₀ : ℝ) ≤ 24 * x := by
        have : Real.exp (-(L / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have : 8 * (M * N) * Real.exp (-(L / 4)) ≤ 8 * (M * N) := by
          have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 8 * (M * N) by positivity)
          linarith
        linarith
      have h2 : Real.log Q₀ ≤ Real.log 24 + L := by
        calc Real.log Q₀ ≤ Real.log (24 * x) := Real.log_le_log hQpos h1
          _ = Real.log 24 + L := by rw [Real.log_mul (by norm_num) hx0.ne']
      linarith
  have hlK : 1 + Real.log K ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
    · have hKpos : (0 : ℝ) < K := by exact_mod_cast hpos
      have h1 : (K : ℝ) ≤ 12 * x := by linarith
      have h2 : Real.log K ≤ Real.log 12 + L := by
        calc Real.log K ≤ Real.log (12 * x) := Real.log_le_log hKpos h1
          _ = Real.log 12 + L := by rw [Real.log_mul (by norm_num) hx0.ne']
      linarith
  have hΩb : (4 * L ^ β + 2 * Real.log (2 * N)) / Real.log 2 ≤ Rg.Omb β L := by
    unfold Rg.Omb
    apply div_le_div_of_nonneg_right _ hlog2.le
    have h2N : 2 * N ≤ 3 * x := by
      have : 2 * N ≤ M * N := mul_le_mul_of_nonneg_right hM2 hN0.le
      linarith
    have h1 : Real.log (2 * N) ≤ Real.log 3 + L := by
      calc Real.log (2 * N) ≤ Real.log (3 * x) := Real.log_le_log (by positivity) h2N
        _ = Real.log 3 + L := by rw [Real.log_mul (by norm_num) hx0.ne']
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    linarith
  have hT1 := parte_T1 (k := (O.J.card : ℝ)) (nA := (O.nA : ℝ))
    (Ω := (4 * L ^ β + 2 * Real.log (2 * N)) / Real.log 2) (m := 3 * Real.exp (-(L ^ α)))
    (Bb := L ^ C) (A₀ := A₀) (K := K) (Q₀ := Q₀) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hΩ0 hm0
    hY1' hL1 hMN0.le hK2 hK4 hq₁0 hYQ hlQ hlK
  have hT1f : (O.J.card : ℝ) * ((O.nA : ℝ) * ((4 * L ^ β + 2 * Real.log (2 * N)) / Real.log 2) +
      (O.nA : ℝ) ^ 2) * (3 * Real.exp (-(L ^ α))) * (L ^ C) ^ 2 *
      (3072 * L ^ 3 + 512 * q₁ * L ^ 2 + 155648 * (L ^ (3 * A₀) * L ^ 3)) ≤ L ^ (-A) / 3 := by
    have hLC : 0 ≤ (L ^ C) ^ 2 := sq_nonneg _
    have hq : 0 ≤ 3072 * L ^ 3 + 512 * q₁ * L ^ 2 + 155648 * (L ^ (3 * A₀) * L ^ 3) := by positivity
    calc (O.J.card : ℝ) * ((O.nA : ℝ) * ((4 * L ^ β + 2 * Real.log (2 * N)) / Real.log 2) +
          (O.nA : ℝ) ^ 2) * (3 * Real.exp (-(L ^ α))) * (L ^ C) ^ 2 *
          (3072 * L ^ 3 + 512 * q₁ * L ^ 2 + 155648 * (L ^ (3 * A₀) * L ^ 3))
        ≤ (O.J.card : ℝ) * ((O.nA : ℝ) * Rg.Omb β L + (O.nA : ℝ) ^ 2) * (3 * Real.exp (-(L ^ α))) *
          (L ^ C) ^ 2 * (3072 * L ^ 3 + 512 * q₁ * L ^ 2 + 155648 * (L ^ (3 * A₀) * L ^ 3)) := by
          have hk0 : (0 : ℝ) ≤ O.J.card := Nat.cast_nonneg _
          have hnA0 : (0 : ℝ) ≤ O.nA := Nat.cast_nonneg _
          have h1 : (O.nA : ℝ) * ((4 * L ^ β + 2 * Real.log (2 * N)) / Real.log 2) + (O.nA : ℝ) ^ 2 ≤
              (O.nA : ℝ) * Rg.Omb β L + (O.nA : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hΩb hnA0; linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hk0) hm0) hLC) hq
      _ ≤ L ^ (-A) / 3 := by rw [hk']; exact hRg.T1
  -- ===== soma em e =====
  set aT := 2 * (L ^ C) ^ 2 * (337 * L ^ (3 * A₀)) * (495 * Rg.epsb α jj k L + C₁ * G ^ 7 / κ ^ 2)
    with haTd
  set bT := 48 * (L ^ C) ^ 2 * 2 * L ^ (-A₁) with hbTd
  have hYMN0 : 0 ≤ Y * (M * N) := by positivity
  have hεbb : εb ≤ Rg.epsb α jj k L := by
    rw [hεbd]; unfold Rg.epsb
    have e1 : (Real.log O.x) ^ O.α = L ^ α := rfl
    rw [e1, hk']
    gcongr
  have hNbG : Nb ≤ G := by
    refine le_trans ?_ hRg.gNb
    rw [hNbd]; unfold Rg.Nbb
    rw [hk']
    gcongr
  have hSbG : Sb ^ 5 ≤ G := by
    have := hRg.gSb; rw [hSbd, hk']; exact this
  have hTupG : ((O.Tup (O.nA + 1)).card : ℝ) ≤ G := by
    refine (card_Tup_le H.hx hS (O.nA + 1)).trans ?_
    rw [hk']; exact hRg.gTup
  have hAfG : ((Afam O.α O.x O.J).card : ℝ) ≤ G := by
    refine (card_Afam_le_S H.hx hS).trans ?_
    rw [hk']; exact hRg.gAf
  refine h91.trans ?_
  refine (add_le_add (b := Y * (M * N) * (L ^ (-A) / 3))
    (hT1.trans (mul_le_mul_of_nonneg_left hT1f hYMN0))
    (Finset.sum_le_sum (g := fun _ => Y * (M * N) * (aT + bT)) ?_)).trans ?_
  · intro e he
    have h2e := h2E e he
    rw [mul_add]
    refine (add_le_add (b := Y * (M * N) * aT) (d := Y * (M * N) * bT) ?_ ?_).trans (le_of_eq (by ring))
    · -- T2
      have hc0 : (0 : ℝ) ≤ ((2 * ⌈18 * (2 : ℝ) ^ e * O.Y⌉ + 17 : ℤ) : ℝ) := by
        have : (0 : ℤ) ≤ ⌈18 * (2 : ℝ) ^ e * O.Y⌉ := Int.ceil_nonneg (by positivity)
        exact_mod_cast (show (0 : ℤ) ≤ 2 * ⌈18 * (2 : ℝ) ^ e * O.Y⌉ + 17 by omega)
      have hcG : ((2 * ⌈18 * (2 : ℝ) ^ e * O.Y⌉ + 17 : ℤ) : ℝ) ≤ G := by
        refine le_trans ?_ hRg.g18
        have h1 := Int.ceil_lt_add_one (18 * (2 : ℝ) ^ e * O.Y)
        push_cast
        have h2 : 18 * (2 : ℝ) ^ e * Y ≤ 18 * 2 ^ E * Real.exp (2 * L ^ β) := by gcongr
        show 2 * (⌈18 * (2 : ℝ) ^ e * Y⌉ : ℝ) + 17 ≤ _
        linarith
      have hμ0 : 0 ≤ (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-(1 / 100 : ℝ)) :=
        Real.rpow_nonneg (le_min (by positivity) hN0.le) _
      have hκV0 : 0 ≤ (O.V ^ (O.nA + 1))⁻¹ := by positivity
      refine (parte_T2 e hV0 hV1 hHs0 hY hM0 hN0 hεb0 hC₁ hSb0 hμ0 hNb0 hκV0
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) hc0).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hYMN0
      rw [haTd]
      have hprod : ((2 * ⌈18 * (2 : ℝ) ^ e * O.Y⌉ + 17 : ℤ) : ℝ) * Sb ^ 5 * Nb * (O.V ^ (O.nA + 1))⁻¹ *
          ((O.Tup (O.nA + 1)).card : ℝ) * ((Afam O.α O.x O.J).card : ℝ) * (1 / O.V) ≤
          G * G * G * G * G * G * G := by
        have h1 : (0 : ℝ) ≤ 1 / O.V := le_of_lt (one_div_pos.mpr hV0)
        have h5 : 0 ≤ Sb ^ 5 := pow_nonneg hSb0 5
        have hT0 : (0 : ℝ) ≤ ((O.Tup (O.nA + 1)).card : ℝ) := Nat.cast_nonneg _
        have hF0 : (0 : ℝ) ≤ ((Afam O.α O.x O.J).card : ℝ) := Nat.cast_nonneg _
        have hκV0' : 0 ≤ (O.V ^ (O.nA + 1))⁻¹ := inv_nonneg.mpr (pow_nonneg hV0.le _)
        have g2 : 0 ≤ G * G := mul_nonneg hG0 hG0
        have g3 : 0 ≤ G * G * G := mul_nonneg g2 hG0
        have g4 : 0 ≤ G * G * G * G := mul_nonneg g3 hG0
        have g5 : 0 ≤ G * G * G * G * G := mul_nonneg g4 hG0
        have g6 : 0 ≤ G * G * G * G * G * G := mul_nonneg g5 hG0
        have p2 := mul_le_mul hcG hSbG h5 hG0
        have p3 := mul_le_mul p2 hNbG hNb0 g2
        have p4 := mul_le_mul p3 hκV hκV0' g3
        have p5 := mul_le_mul p4 hTupG hT0 g4
        have p6 := mul_le_mul p5 hAfG hF0 g5
        exact mul_le_mul p6 hVinv h1 g6
      have hX : ((2 * ⌈18 * (2 : ℝ) ^ e * O.Y⌉ + 17 : ℤ) : ℝ) * C₁ * Sb ^ 5 *
          (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-(1 / 100 : ℝ)) * Nb * (O.V ^ (O.nA + 1))⁻¹ *
          ((O.Tup (O.nA + 1)).card : ℝ) * (((Afam O.α O.x O.J).card : ℝ) / O.V) ≤ C₁ * G ^ 7 / κ ^ 2 := by
        have e1 : ((2 * ⌈18 * (2 : ℝ) ^ e * O.Y⌉ + 17 : ℤ) : ℝ) * C₁ * Sb ^ 5 *
            (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-(1 / 100 : ℝ)) * Nb * (O.V ^ (O.nA + 1))⁻¹ *
            ((O.Tup (O.nA + 1)).card : ℝ) * (((Afam O.α O.x O.J).card : ℝ) / O.V) =
            C₁ * (((2 * ⌈18 * (2 : ℝ) ^ e * O.Y⌉ + 17 : ℤ) : ℝ) * Sb ^ 5 * Nb * (O.V ^ (O.nA + 1))⁻¹ *
              ((O.Tup (O.nA + 1)).card : ℝ) * ((Afam O.α O.x O.J).card : ℝ) * (1 / O.V)) *
            (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-(1 / 100 : ℝ)) := by ring
        rw [e1]
        have hG7 : G * G * G * G * G * G * G = G ^ 7 := by ring
        rw [hG7] at hprod
        have hp0 : 0 ≤ ((2 * ⌈18 * (2 : ℝ) ^ e * O.Y⌉ + 17 : ℤ) : ℝ) * Sb ^ 5 * Nb *
            (O.V ^ (O.nA + 1))⁻¹ * ((O.Tup (O.nA + 1)).card : ℝ) * ((Afam O.α O.x O.J).card : ℝ) *
            (1 / O.V) := by
          have hc0' := hc0
          have h5 : 0 ≤ Sb ^ 5 := pow_nonneg hSb0 5
          have hκV0' : 0 ≤ (O.V ^ (O.nA + 1))⁻¹ := inv_nonneg.mpr (pow_nonneg hV0.le _)
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc0' h5) hNb0)
            hκV0') (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (le_of_lt (one_div_pos.mpr hV0))
        calc C₁ * (((2 * ⌈18 * (2 : ℝ) ^ e * O.Y⌉ + 17 : ℤ) : ℝ) * Sb ^ 5 * Nb * (O.V ^ (O.nA + 1))⁻¹ *
              ((O.Tup (O.nA + 1)).card : ℝ) * ((Afam O.α O.x O.J).card : ℝ) * (1 / O.V)) *
              (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-(1 / 100 : ℝ))
            ≤ C₁ * G ^ 7 * (κ ^ 2)⁻¹ := by
              gcongr
              exact hμ e
          _ = C₁ * G ^ 7 / κ ^ 2 := by ring
      have hεb495 : 495 * εb ≤ 495 * Rg.epsb α jj k L := by linarith
      have hLC : 0 ≤ 2 * (L ^ C) ^ 2 * (337 * L ^ (3 * A₀)) := by positivity
      have := add_le_add hεb495 hX
      calc 2 * (L ^ C) ^ 2 * (337 * L ^ (3 * A₀)) * (495 * εb +
            ((2 * ⌈18 * (2 : ℝ) ^ e * O.Y⌉ + 17 : ℤ) : ℝ) * C₁ * Sb ^ 5 *
            (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-(1 / 100 : ℝ)) * Nb * (O.V ^ (O.nA + 1))⁻¹ *
            ((O.Tup (O.nA + 1)).card : ℝ) * (((Afam O.α O.x O.J).card : ℝ) / O.V))
          ≤ 2 * (L ^ C) ^ 2 * (337 * L ^ (3 * A₀)) * (495 * Rg.epsb α jj k L + C₁ * G ^ 7 / κ ^ 2) :=
            mul_le_mul_of_nonneg_left this hLC
        _ = _ := rfl
    · -- T3
      have hX := delta96_le (O := O) (R := R) (Nt := Nt) (B := B) (Ξ := L ^ A₀) (Λ := L ^ α)
        (Pmin := Real.exp (L ^ α)) (r₀ := r₀) (lmax := L ^ β) hC₁ hΔ0 hKc e hY hM0 hN0 hRc0 hW96 hFc0 hQ0'
      have hδ0 : 0 ≤ O.delta96 C₁ R Nt B (L ^ A₀) (L ^ α) (Real.exp (L ^ α))
          (3 * O.J.card * Real.exp (-(L ^ α))) r₀ Kc (L ^ β) e := by
        unfold delta96
        have h1 := O.cotaMomT_nonneg R Nt B (L ^ A₀) (L ^ α) (Real.exp (L ^ α)) hΔ0 r₀ hRc0
        have hA' : 0 < (2 : ℝ) ^ e * O.Y * O.M := by positivity
        have h2 := cotaV_nonneg (O := O) (θ := 1 / 100) (Dd := (2 : ℝ) ^ e) (N := 2 * R) (K := Kc)
          hC₁ hY hA' hN0 (by positivity) (Pr := Real.exp (2 * L ^ β) ^ O.e0 R)
          (Pr₁ := (Real.exp (2 * L ^ β) + 1) ^ O.e0 R) (Δb := 100) (by positivity) (by positivity)
          hFc0 hQ0' (by norm_num)
        have h3 : 0 ≤ O.W96 R ^ (2 * R) := pow_nonneg hW96 _
        have h4 : (0 : ℝ) ≤ ((O.Kp R e : ℕ) : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) (O.Kp R e); linarith
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) (mul_nonneg (mul_nonneg h2 h4) h3)
      have hXpos : 0 < (2 : ℝ) ^ e * O.Y * O.M * (O.N + 1) := by positivity
      have hρ0 : 0 ≤ 256 * O.cotaMomT R Nt B (L ^ A₀) (L ^ α) (Real.exp (L ^ α))
          (3 * O.J.card * Real.exp (-(L ^ α))) r₀ +
          (((O.Kp R e : ℕ) : ℝ) + 1) * O.W96 R ^ (2 * R) *
            O.tau0 C₁ e (2 * R) Kc (Real.exp (2 * L ^ β) ^ O.e0 R)
              ((Real.exp (2 * L ^ β) + 1) ^ O.e0 R) (O.Fc96 (L ^ β)) (O.Q96 (L ^ β)) :=
        (mul_nonneg_iff_of_pos_left hXpos).mp (hδ0.trans hX)
      have hρ : 256 * O.cotaMomT R Nt B (L ^ A₀) (L ^ α) (Real.exp (L ^ α))
          (3 * O.J.card * Real.exp (-(L ^ α))) r₀ +
          (((O.Kp R e : ℕ) : ℝ) + 1) * O.W96 R ^ (2 * R) *
            O.tau0 C₁ e (2 * R) Kc (Real.exp (2 * L ^ β) ^ O.e0 R)
              ((Real.exp (2 * L ^ β) + 1) ^ O.e0 R) (O.Fc96 (L ^ β)) (O.Q96 (L ^ β))
          ≤ L ^ (-(2 * R * A₁ : ℝ)) := by
        have := hTau e he
        linarith
      have hc0 : (0 : ℝ) ≤ (((2 * ⌈512 * (R : ℝ) * (18 * (2 : ℝ) ^ e * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      have hce : (((2 * ⌈512 * (R : ℝ) * (18 * (2 : ℝ) ^ e * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) ≤
          16 * Real.exp (2 * R) := by
        refine le_trans ?_ hRg.ce
        have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 512 * (R : ℝ) * (18 * (2 : ℝ) ^ e * O.Y) by positivity)
        have h2 : 512 * (R : ℝ) * (18 * (2 : ℝ) ^ e * Y) ≤ 512 * (R : ℝ) * (18 * 2 ^ E * Real.exp (2 * L ^ β)) := by
          gcongr
        push_cast
        show (2 * (⌈512 * (R : ℝ) * (18 * (2 : ℝ) ^ e * Y)⌉₊ : ℝ) + 1) * 17 ≤ _
        linarith
      have h := termoR_le (V := O.V) (Bb := L ^ C) (A₁ := A₁) hR1 hV0.le hY hM0 hN0 hL1 hc0 hce hρ0 hρ
        hδ0 hX
      refine h.trans ?_
      rw [hbTd]
      have hV2 : O.V ^ 2 ≤ 1 := pow_le_one₀ hV0.le hV1
      have hLA1' : 0 ≤ L ^ (-A₁) := Real.rpow_nonneg hL0.le _
      have hN1 : O.N + 1 ≤ 2 * O.N := by show N + 1 ≤ 2 * N; linarith
      have hLC : 0 ≤ (L ^ C) ^ 2 := sq_nonneg _
      calc 3 * 16 * O.V ^ 2 * (L ^ C) ^ 2 * O.Y * O.M * (O.N + 1) * L ^ (-A₁)
          ≤ 3 * 16 * 1 * (L ^ C) ^ 2 * O.Y * O.M * (2 * O.N) * L ^ (-A₁) := by
            have hYM0 : 0 ≤ O.Y * O.M := by show 0 ≤ Y * M; positivity
            gcongr
        _ = Y * (M * N) * (48 * (L ^ C) ^ 2 * 2 * L ^ (-A₁)) := by
            show 3 * 16 * 1 * (L ^ C) ^ 2 * Y * M * (2 * N) * L ^ (-A₁) = _
            ring
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hT2 := hRg.T2
    have hT3 := hRg.T3
    have e1 : (E : ℝ) * (Y * (M * N) * (aT + bT)) = Y * (M * N) * ((E : ℝ) * aT + (E : ℝ) * bT) := by ring
    rw [e1]
    have h2 : (E : ℝ) * aT + (E : ℝ) * bT ≤ L ^ (-A) / 3 + L ^ (-A) / 3 := add_le_add hT2 hT3
    have h3 := mul_le_mul_of_nonneg_left h2 hYMN0
    show Y * (M * N) * (L ^ (-A) / 3) + Y * (M * N) * ((E : ℝ) * aT + (E : ℝ) * bT) ≤
      M * N * Y * L ^ (-A)
    have e2 : Y * (M * N) * (L ^ (-A) / 3) + Y * (M * N) * (L ^ (-A) / 3 + L ^ (-A) / 3) =
        M * N * Y * L ^ (-A) := by ring
    linarith

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.menores_escala
