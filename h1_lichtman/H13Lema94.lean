/-
# O Lema 9.4 de Lichtman (forma explícita) a partir da Corolário 10.1   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3". Este arquivo prova a forma explícita do Lema 9.4 de
  Lichtman (arXiv 2611.28392, (9.20), prova em §10 via (9.19) e a média de uma aresta): numa escala
  D, κ·|⟨f, Tf⟩ − ⟨f, Af⟩| é pequeno, com A = GTG e G o indicador dos estados bons (`bomL`). É a
  hipótese `h94` de `prop91_de_94_96` (H13Montagem9), agora a partir da Corolário 10.1.

DEFINIÇÕES (O : DadosOp)
  psT t, psG g   = os primos de c = ∏t e de a_g = ∏g;  Vt D t = os v = (x, y) com (v, t) estado.
  κ = V^{−(nA+1)}, A = D·Y·M, W = ⌈18·D·Y⌉, Kset = [−⌈9Y⌉, ⌈9Y⌉] ∩ ℤ.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `prod_psT`, `prod_psG`, `disj_psT_psG`, `prod_ps_inv_le` : ∏_{p | c·a_g} 1/(p+1) ≤ 1/(c·a_g).
  * `soma_estados` : Σ_{s estado} F(s) = Σ_t Σ_{v ∈ Vt} F(v, t).
  * `pair_menos_pairA_le` : ‖Pair − PairA‖ ≤ 2Bb²·Σ_s [s ruim]·Σ_{s'} ‖T(s, s')‖  ((9.19) e T hermitiana).
  * `soma_Hmin_le` : Σ_{k ∈ K} ‖H^min(k; a, b)‖ ≤ 1 + #K·16L^{3A₀}/Y.
  * `cota_alvo` : a contagem dos v com alvo relativo admissível e r_v ∈ [a, b] obedece à cota por
        intervalo 33·M₀·(b − a) + #W·E₀ (Corolário 10.1 para cada w₁, mais `soma_sobreposicao`).
  * `conta_ruins` : Σ_{v ruim} #{w₁ admissíveis} ≤ K·(len1 + len2) + E·(num1 + num2).
  * `lema94` : com `Cor101 C θ` (C ≥ 0), A ≥ 2, N ≥ 2, Y^{−7/10} < 1, 100e^{−λ} < 1, e cotas
        uniformes len1 + len2 ≤ εb, num1 + num2 ≤ Nb, c·a_g ≤ Sb, Σ_k ‖H^min‖ ≤ Hs:
        κ·‖Pair D − PairA bomL D‖ ≤ 2Bb²·Hs·(33·15·(6/π²)·A·N·εb
                                        + (2W+17)·C·A·N·Sb⁵·min(A,N)^{−θ}·Nb·κ·#Tup·#𝒜/V).

HIPÓTESES (não provadas aqui)
  * `Cor101 C θ` : a Corolário 10.1 de Lichtman (hipótese própria; definição em H13Cor101).
  * condições de tamanho: `Dados.Hip`, `HipSup`, V_i > 0, A ≥ 2, N ≥ 2, Y^{−7/10} < 1,
    100e^{−λ_{i*}} < 1, L ≥ 1, A₀ > 0.

DE ONDE VÊM AS HIPÓTESES
  * `Cor101`: Lema A.1 de Lü–Wang–Wu (arXiv 2610.20242, Apêndice A), somado sobre as classes de
    SL₂(Z/SZ) com as retas prescritas (Lichtman, prova da Cor. 10.1).
  * tamanho: Lichtman (3.1), (6.1)–(6.2), (9.5)–(9.7).
-/
import H13Relativo
import Mathlib.Tactic

open Finset

open scoped InnerProductSpace

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable (O : DadosOp)

/-- Os primos de uma família de tuplas. -/
def psT {n : ℕ} (t : O.J → Fin n → ℕ) : Finset ℕ :=
  Finset.univ.biUnion (fun i : O.J => Finset.univ.image (t i))

/-- Os primos de uma escolha `g`. -/
def psG (g : O.J → ℕ) : Finset ℕ := Finset.univ.image g

/-- Os `v` acima da tupla `t`. -/
noncomputable def Vt (Dd : ℝ) (t : O.J → Fin (O.nA + 1) → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc ⌈Dd * O.Y * O.M⌉₊ ⌊16 * Dd * O.Y * O.M⌋₊ ×ˢ Finset.Icc ⌈O.N⌉₊ ⌊2 * O.N⌋₊).filter
    (fun v => Nat.Coprime v.1 v.2 ∧ prodTup t ∣ v.1)

variable {O}

/-! ## 1. Os primos de c e de a_g -/

theorem psT_primo {n : ℕ} {t : O.J → Fin n → ℕ} (ht : t ∈ O.Tup n) :
    ∀ p ∈ O.psT t, p.Prime := by
  intro p hp
  obtain ⟨i, -, hpi⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hpi
  exact prime_of_mem_Pint ((mem_Tup.mp ht i).1 j)

theorem psT_dvd {n : ℕ} {t : O.J → Fin n → ℕ} {p : ℕ} (hp : p ∈ O.psT t) : p ∣ prodTup t := by
  obtain ⟨i, -, hpi⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hpi
  unfold prodTup
  exact (Finset.dvd_prod_of_mem (t i) (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ l, t i l) (Finset.mem_univ i))

theorem psG_primo {g : O.J → ℕ} (hg : g ∈ Afam O.α O.x O.J) : ∀ p ∈ O.psG g, p.Prime := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  exact prime_of_mem_Pint (mem_Afam.mp hg i)

theorem psG_dvd {g : O.J → ℕ} {p : ℕ} (hp : p ∈ O.psG g) : p ∣ aProd g := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.dvd_prod_of_mem g (Finset.mem_univ i)

theorem psG_inj (HS : O.HipSup) {g : O.J → ℕ} (hg : g ∈ Afam O.α O.x O.J) :
    Function.Injective g := by
  intro i i' h
  by_contra hne
  have hne' : (i : ℕ) ≠ (i' : ℕ) := fun h' => hne (Subtype.ext h')
  have h1 := mem_Afam.mp hg i
  have h2 := mem_Afam.mp hg i'
  rw [h] at h1
  exact Finset.disjoint_left.mp
    (Pint_disjoint (α := O.α) HS.hx (HS.hJ1 i i.2) (HS.hJ1 i' i'.2) hne') h1 h2

theorem prod_psT (HS : O.HipSup) {n : ℕ} {t : O.J → Fin n → ℕ} (ht : t ∈ O.Tup n) :
    ∏ p ∈ O.psT t, (p : ℝ) = prodTup t := by
  unfold psT prodTup
  rw [Finset.prod_biUnion]
  · push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_image (fun a _ b _ h => (mem_Tup.mp ht i).2 h)]
  · intro i _ i' _ hii'
    change Disjoint (Finset.univ.image (t i)) (Finset.univ.image (t i'))
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp hp'
    have h1 : t i j ∈ Pint O.α O.x i := (mem_Tup.mp ht i).1 j
    have h2 : t i' j' ∈ Pint O.α O.x i' := (mem_Tup.mp ht i').1 j'
    have hne : (i : ℕ) ≠ (i' : ℕ) := fun h => hii' (Subtype.ext h)
    rw [hj'] at h2
    exact Finset.disjoint_left.mp
      (Pint_disjoint (α := O.α) HS.hx (HS.hJ1 i i.2) (HS.hJ1 i' i'.2) hne) h1 h2

theorem prod_psG (HS : O.HipSup) {g : O.J → ℕ} (hg : g ∈ Afam O.α O.x O.J) :
    ∏ p ∈ O.psG g, (p : ℝ) = aProd g := by
  unfold psG aProd
  rw [Finset.prod_image (fun a _ b _ h => psG_inj HS hg h)]
  push_cast; rfl

theorem disj_psT_psG (HS : O.HipSup) {n : ℕ} {t : O.J → Fin n → ℕ} (ht : t ∈ O.Tup n)
    {g : O.J → ℕ} (hg : g ∈ Afam O.α O.x O.J) (hgt : ∀ i j, g i ≠ t i j) :
    Disjoint (O.psT t) (O.psG g) := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  obtain ⟨i, -, hpi⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hpi
  obtain ⟨i', -, hi'⟩ := Finset.mem_image.mp hp'
  by_cases hii : i' = i
  · subst hii; exact hgt i' j hi'
  · have hne' : (i' : ℕ) ≠ (i : ℕ) := fun h => hii (Subtype.ext h)
    have h1 := mem_Afam.mp hg i'
    have h2 := (mem_Tup.mp ht i).1 j
    rw [hi'] at h1
    exact Finset.disjoint_left.mp
      (Pint_disjoint (α := O.α) HS.hx (HS.hJ1 i' i'.2) (HS.hJ1 i i.2) hne') h1 h2

theorem prod_ps_eq (HS : O.HipSup) {n : ℕ} {t : O.J → Fin n → ℕ} (ht : t ∈ O.Tup n)
    {g : O.J → ℕ} (hg : g ∈ Afam O.α O.x O.J) (hgt : ∀ i j, g i ≠ t i j) :
    ∏ p ∈ O.psT t ∪ O.psG g, (p : ℝ) = (prodTup t : ℝ) * aProd g := by
  rw [Finset.prod_union (disj_psT_psG HS ht hg hgt), prod_psT HS ht, prod_psG HS hg]

theorem prod_ps_inv_le (HS : O.HipSup) {n : ℕ} {t : O.J → Fin n → ℕ} (ht : t ∈ O.Tup n)
    {g : O.J → ℕ} (hg : g ∈ Afam O.α O.x O.J) (hgt : ∀ i j, g i ≠ t i j) :
    ∏ p ∈ O.psT t ∪ O.psG g, (1 / ((p : ℝ) + 1)) ≤ 1 / ((prodTup t : ℝ) * aProd g) := by
  have hpr : ∀ p ∈ O.psT t ∪ O.psG g, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact psT_primo ht p h
    · exact psG_primo hg p h
  calc ∏ p ∈ O.psT t ∪ O.psG g, (1 / ((p : ℝ) + 1))
      ≤ ∏ p ∈ O.psT t ∪ O.psG g, (1 / (p : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hpr p hp).pos
        exact one_div_le_one_div_of_le hp0 (by linarith)
    _ = 1 / ((prodTup t : ℝ) * aProd g) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, prod_ps_eq HS ht hg hgt]

/-- `Σ_{g ∈ 𝒜} 1/a_g = V`. -/
theorem soma_inv_aProd : ∑ g ∈ Afam O.α O.x O.J, (1 / (aProd g : ℝ)) = O.V := by
  have e : ∀ g : O.J → ℕ, (1 / (aProd g : ℝ)) = ∏ i, (1 / (g i : ℝ)) := by
    intro g; unfold aProd; push_cast; rw [Finset.prod_div_distrib, Finset.prod_const_one]
  simp_rw [e]
  unfold Afam V Vi
  rw [Finset.prod_univ_sum]

/-! ## 2. Estados por tupla -/

theorem soma_estados (Dd : ℝ) (F : O.Est → ℝ) :
    ∑ s ∈ O.estados Dd, F s = ∑ t ∈ O.Tup (O.nA + 1), ∑ v ∈ O.Vt Dd t, F (v, t) := by
  unfold estados Vt
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_filter]

theorem mem_Vt {Dd : ℝ} {t : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1))
    {v : ℕ × ℕ} (hv : v ∈ O.Vt Dd t) : (v, t) ∈ O.estados Dd := by
  unfold Vt at hv
  obtain ⟨hvb, hcop, hdv⟩ := Finset.mem_filter.mp hv
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hvb
  exact mem_estados.mpr ⟨⟨hx, hy, hcop⟩, ht, hdv⟩

/-! ## 3. (9.19) com T hermitiana -/

open Classical in
theorem pair_menos_pairA_le (bom : O.Est → Prop) (Dd : ℝ) {Bb : ℝ} (hBb : 0 ≤ Bb)
    (hb : ∀ n, |O.b n| ≤ Bb) :
    ‖O.Pair Dd - O.PairA bom Dd‖
      ≤ 2 * Bb ^ 2 * ∑ s ∈ O.estados Dd, (if bom s then (0 : ℝ) else 1) *
          ∑ s' ∈ O.estados Dd, ‖O.nucleo Dd s s'‖ := by
  rw [identidade_919]
  have hX : ∀ s s', ‖(O.fv s : ℂ) * O.nucleo Dd s s' * (O.fv s' : ℂ)‖
      ≤ Bb ^ 2 * ‖O.nucleo Dd s s'‖ := by
    intro s s'
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h1 := abs_fv_le hBb hb s
    have h2 := abs_fv_le hBb hb s'
    have h3 := norm_nonneg (O.nucleo Dd s s')
    calc |O.fv s| * ‖O.nucleo Dd s s'‖ * |O.fv s'| ≤ Bb * ‖O.nucleo Dd s s'‖ * Bb := by gcongr
      _ = Bb ^ 2 * ‖O.nucleo Dd s s'‖ := by ring
  set B := ∑ s ∈ O.estados Dd, (if bom s then (0 : ℝ) else 1) *
    ∑ s' ∈ O.estados Dd, ‖O.nucleo Dd s s'‖ with hB
  have hA1 : ‖∑ s ∈ O.estados Dd, ∑ s' ∈ O.estados Dd, (if bom s then (0 : ℂ) else 1) *
      ((O.fv s : ℂ) * O.nucleo Dd s s' * (O.fv s' : ℂ))‖ ≤ Bb ^ 2 * B := by
    refine (norm_sum_le _ _).trans ?_
    rw [hB, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    refine (norm_sum_le _ _).trans ?_
    have e : Bb ^ 2 * ((if bom s then (0 : ℝ) else 1) * ∑ s' ∈ O.estados Dd, ‖O.nucleo Dd s s'‖)
        = ∑ s' ∈ O.estados Dd, (if bom s then (0 : ℝ) else 1) * (Bb ^ 2 * ‖O.nucleo Dd s s'‖) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    refine Finset.sum_le_sum fun s' _ => ?_
    rw [norm_mul]
    by_cases h1 : bom s
    · simp [h1]
    · simp only [h1, ↓reduceIte, norm_one, one_mul]; exact hX s s'
  have hA2 : ‖∑ s ∈ O.estados Dd, ∑ s' ∈ O.estados Dd, (if bom s then (1 : ℂ) else 0) *
      (if bom s' then (0 : ℂ) else 1) * ((O.fv s : ℂ) * O.nucleo Dd s s' * (O.fv s' : ℂ))‖
        ≤ Bb ^ 2 * B := by
    refine (norm_sum_le _ _).trans ?_
    have step1 : ∀ s ∈ O.estados Dd,
        ‖∑ s' ∈ O.estados Dd, (if bom s then (1 : ℂ) else 0) * (if bom s' then (0 : ℂ) else 1) *
          ((O.fv s : ℂ) * O.nucleo Dd s s' * (O.fv s' : ℂ))‖
        ≤ ∑ s' ∈ O.estados Dd, (if bom s' then (0 : ℝ) else 1) * (Bb ^ 2 * ‖O.nucleo Dd s s'‖) := by
      intro s _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s' _ => ?_)
      rw [norm_mul, norm_mul]
      have hX' := hX s s'
      have h0 : 0 ≤ Bb ^ 2 * ‖O.nucleo Dd s s'‖ := by positivity
      by_cases h1 : bom s <;> by_cases h2 : bom s' <;>
        simp only [h1, h2, ↓reduceIte, norm_one, norm_zero, one_mul, zero_mul, mul_zero,
          mul_one, le_refl] <;> linarith
    refine (Finset.sum_le_sum step1).trans ?_
    rw [Finset.sum_comm, hB, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun s' hs' => ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have e : ∑ s ∈ O.estados Dd, ‖O.nucleo Dd s s'‖ = ∑ s ∈ O.estados Dd, ‖O.nucleo Dd s' s‖ := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [nucleo_simm Dd hs' hs, RCLike.norm_conj]
    rw [e]; ring
  calc ‖(∑ s ∈ O.estados Dd, ∑ s' ∈ O.estados Dd, (if bom s then (0 : ℂ) else 1) *
          ((O.fv s : ℂ) * O.nucleo Dd s s' * (O.fv s' : ℂ)))
        + ∑ s ∈ O.estados Dd, ∑ s' ∈ O.estados Dd, (if bom s then (1 : ℂ) else 0) *
          (if bom s' then (0 : ℂ) else 1) * ((O.fv s : ℂ) * O.nucleo Dd s s' * (O.fv s' : ℂ))‖
      ≤ Bb ^ 2 * B + Bb ^ 2 * B := (norm_add_le _ _).trans (add_le_add hA1 hA2)
    _ = 2 * Bb ^ 2 * B := by ring

/-! ## 4. Núcleo, H^min -/

theorem soma_nucleo_le (Dd : ℝ) (s : O.Est) :
    ∑ s' ∈ O.estados Dd, ‖O.nucleo Dd s s'‖
      ≤ (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
        ∑ l : O.J → Fin (O.nA + 1), ∑ s' ∈ O.estados Dd, ‖O.termoT Dd l s s'‖ := by
  have h1 : ∀ s', ‖O.nucleo Dd s s'‖
      ≤ (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) * ∑ l, ‖O.termoT Dd l s s'‖ := by
    intro s'
    unfold nucleo
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  calc ∑ s' ∈ O.estados Dd, ‖O.nucleo Dd s s'‖
      ≤ ∑ s' ∈ O.estados Dd, (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
          ∑ l, ‖O.termoT Dd l s s'‖ := Finset.sum_le_sum fun s' _ => h1 s'
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

theorem soma_Hmin_le {L A₀ Y : ℝ} (hL : 1 ≤ L) (hA : 0 < A₀) (hY : 0 < Y) (a b : ℤ)
    (Ks : Finset ℤ) :
    ∑ k ∈ Ks, ‖Hmin L A₀ Y k a b‖ ≤ 1 + Ks.card * (16 * L ^ (3 * A₀) / Y) := by
  have h1 : ∀ k, ‖Hmin L A₀ Y k a b‖ ≤ (if fase k a b = 0 then (1 : ℝ) else 0)
      + 16 * L ^ (3 * A₀) / Y := fun k =>
    (norm_Hmin_le_bruto L A₀ Y k a b).trans (add_le_add le_rfl (norm_Hmaj_le hL hA hY k a b))
  have hc : (Ks.filter (fun k => fase k a b = 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro k₁ hk₁ k₂ hk₂
    have e1 := (Finset.mem_filter.mp hk₁).2
    have e2 := (Finset.mem_filter.mp hk₂).2
    unfold fase at e1 e2
    omega
  have hc' : ((Ks.filter (fun k => fase k a b = 0)).card : ℝ) ≤ 1 := by exact_mod_cast hc
  calc ∑ k ∈ Ks, ‖Hmin L A₀ Y k a b‖
      ≤ ∑ k ∈ Ks, ((if fase k a b = 0 then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / Y) :=
        Finset.sum_le_sum fun k _ => h1 k
    _ = ((Ks.filter (fun k => fase k a b = 0)).card : ℝ) + Ks.card * (16 * L ^ (3 * A₀) / Y) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 + Ks.card * (16 * L ^ (3 * A₀) / Y) := by linarith

/-! ## 5. A cota por intervalo da contagem dos alvos (Corolário 10.1) -/

theorem cntF_add {ι : Type*} {P : Finset ι} {q ρ : ι → ℝ} (f g : ℝ → ℝ) :
    cntF P q ρ (fun r => f r + g r) = cntF P q ρ f + cntF P q ρ g := by
  unfold cntF
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

open Classical in
theorem cota_alvo {C θ : ℝ} (hC : Cor101 C θ) (hC0 : 0 ≤ C) (HS : O.HipSup) {Dd : ℝ}
    (hA2 : 2 ≤ Dd * O.Y * O.M) (hN2 : 2 ≤ O.N) {t : O.J → Fin (O.nA + 1) → ℕ}
    (ht : t ∈ O.Tup (O.nA + 1)) {g : O.J → ℕ} (hg : g ∈ Afam O.α O.x O.J)
    (w₂ : ℤ) (W : Finset ℤ) :
    CotaIntervalo (W ×ˢ O.Vt Dd t)
      (fun p => if condW p.2 (aProd g) w₂ p.1 then (1 : ℝ) else 0) (fun p => rV p.2)
      (33 * (Dd * O.Y * O.M * O.N * 15 * (6 / Real.pi ^ 2) *
        ∏ p ∈ O.psT t ∪ O.psG g, (1 / ((p : ℝ) + 1))))
      (W.card * (C * (Dd * O.Y * O.M) * O.N * (∏ p ∈ O.psT t ∪ O.psG g, (p : ℝ)) ^ 5 *
        (min (Dd * O.Y * O.M) O.N) ^ (-θ))) := by
  intro a b hab
  set A := Dd * O.Y * O.M with hAdef
  set ps := O.psT t ∪ O.psG g with hps
  set M₀ := A * O.N * 15 * (6 / Real.pi ^ 2) * ∏ p ∈ ps, (1 / ((p : ℝ) + 1)) with hM₀
  set E₀ := C * A * O.N * (∏ p ∈ ps, (p : ℝ)) ^ 5 * (min A O.N) ^ (-θ) with hE₀
  have hA0 : 0 < A := by linarith
  have hN0 : 0 < O.N := by linarith
  have hprimos : ∀ p ∈ ps, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact psT_primo ht p h
    · exact psG_primo hg p h
  have hM0 : 0 ≤ M₀ := by
    have : 0 ≤ ∏ p ∈ ps, (1 / ((p : ℝ) + 1)) := Finset.prod_nonneg fun p _ => by positivity
    have hpi : 0 < Real.pi ^ 2 := by positivity
    rw [hM₀]; positivity
  have hE0 : 0 ≤ E₀ := by
    have h1 : 0 ≤ ∏ p ∈ ps, (p : ℝ) := Finset.prod_nonneg fun p _ => Nat.cast_nonneg _
    have h2 : 0 ≤ (min A O.N) ^ (-θ) := Real.rpow_nonneg (le_min hA0.le hN0.le) _
    rw [hE₀]; positivity
  have hw : ∀ w₁ ∈ W, ∑ v ∈ O.Vt Dd t, (if condW v (aProd g) w₂ w₁ then (1 : ℝ) else 0) *
      indI a b (rV v) ≤ M₀ * lenW a b w₁ w₂ + E₀ := by
    intro w₁ _
    have hsum : ∑ v ∈ O.Vt Dd t, (if condW v (aProd g) w₂ w₁ then (1 : ℝ) else 0) *
        indI a b (rV v)
        = (((O.Vt Dd t).filter (fun v => condW v (aProd g) w₂ w₁ ∧ a ≤ rV v ∧ rV v ≤ b)).card
          : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold indI
      by_cases h1 : condW v (aProd g) w₂ w₁ <;> by_cases h2 : (a ≤ rV v ∧ rV v ≤ b) <;>
        simp [h1, h2]
    rw [hsum]
    have hlW := lenW_nonneg a b w₁ w₂
    by_cases hg1 : Int.gcd w₁ w₂ = 1
    swap
    · have hemp : (O.Vt Dd t).filter (fun v => condW v (aProd g) w₂ w₁ ∧ a ≤ rV v ∧ rV v ≤ b)
          = ∅ := Finset.filter_false_of_mem fun v _ h => hg1 h.1.1
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    -- os v contados estão em [loW, hiW]
    have hloc : ∀ v ∈ (O.Vt Dd t).filter (fun v => condW v (aProd g) w₂ w₁ ∧ a ≤ rV v ∧ rV v ≤ b),
        loW a w₁ w₂ ≤ rV v ∧ rV v ≤ hiW b w₁ w₂ := by
      intro v hv
      obtain ⟨-, ⟨-, -, hτ1, hτ2⟩, hav, hvb⟩ := Finset.mem_filter.mp hv
      have hr0 := rV_nonneg v
      have hr1 := rV_le_one v
      obtain ⟨hi1, hi2⟩ := intW_de_tau hr0 hr1 hτ1 hτ2
      exact ⟨max_le (max_le hav hr0) hi1, le_min (le_min hvb hr1) hi2⟩
    by_cases hlh : loW a w₁ w₂ ≤ hiW b w₁ w₂
    swap
    · have hemp : (O.Vt Dd t).filter (fun v => condW v (aProd g) w₂ w₁ ∧ a ≤ rV v ∧ rV v ≤ b)
          = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨h1, h2⟩ := hloc v hv
        exact hlh (h1.trans h2)
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    -- aplica a Corolário 10.1
    set u : ℕ → ℤ × ℤ := fun p => if p ∈ O.psT t then ((1 : ℤ), (0 : ℤ)) else (w₁, w₂) with hu
    have hnd : ∀ p ∈ ps, ¬ ((p : ℤ) ∣ (u p).1 ∧ (p : ℤ) ∣ (u p).2) := by
      intro p hp ⟨h1, h2⟩
      have hpp := hprimos p hp
      by_cases hpt : p ∈ O.psT t
      · simp only [hu, hpt, ↓reduceIte] at h1
        have : p ∣ 1 := by exact_mod_cast h1
        exact hpp.one_lt.ne' (Nat.dvd_one.mp this)
      · simp only [hu, hpt, ↓reduceIte] at h1 h2
        have h3 := Int.dvd_gcd h1 h2
        rw [hg1] at h3
        have : p ∣ 1 := by exact_mod_cast h3
        exact hpp.one_lt.ne' (Nat.dvd_one.mp this)
    have hlo0 : 0 ≤ loW a w₁ w₂ := (le_max_right a 0).trans (le_max_left _ _)
    have hhi1 : hiW b w₁ w₂ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hcor := cor101_le hC hA2 hN2 hprimos hnd (le_refl (1 : ℝ)) (by norm_num : (1 : ℝ) ≤ 16)
      (le_refl (16 : ℝ)) (le_refl (1 : ℝ)) (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (2 : ℝ) ≤ 16) hlo0 hlh hhi1
    have hsub : (O.Vt Dd t).filter (fun v => condW v (aProd g) w₂ w₁ ∧ a ≤ rV v ∧ rV v ≤ b)
        ⊆ (Finset.Icc 1 ⌊16 * A⌋₊ ×ˢ Finset.Icc 1 ⌊16 * O.N⌋₊).filter (fun v : ℕ × ℕ =>
          Nat.Coprime v.1 v.2 ∧ 1 ≤ (v.1 : ℝ) / A ∧ (v.1 : ℝ) / A ≤ 16 ∧ 1 ≤ (v.2 : ℝ) / O.N ∧
          (v.2 : ℝ) / O.N ≤ 2 ∧ loW a w₁ w₂ ≤ rV v ∧ rV v ≤ hiW b w₁ w₂ ∧
          ∀ p ∈ ps, (p : ℤ) ∣ (v.1 : ℤ) * (u p).1 + (x0V v : ℤ) * (u p).2) := by
      intro v hv
      obtain ⟨hlo, hhi⟩ := hloc v hv
      obtain ⟨hvV, ⟨-, hline, -, -⟩, -, -⟩ := Finset.mem_filter.mp hv
      unfold Vt at hvV
      obtain ⟨hvb, hcop, hdv⟩ := Finset.mem_filter.mp hvV
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hvb
      obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
      obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hy
      have hxA : A ≤ (v.1 : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hx1)
      have hxA' : (v.1 : ℝ) ≤ 16 * A := by
        have := Nat.floor_le (by linarith : (0 : ℝ) ≤ 16 * Dd * O.Y * O.M)
        have h' : (v.1 : ℝ) ≤ (⌊16 * Dd * O.Y * O.M⌋₊ : ℝ) := by exact_mod_cast hx2
        rw [hAdef]; linarith
      have hyN : O.N ≤ (v.2 : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hy1)
      have hyN' : (v.2 : ℝ) ≤ 2 * O.N := by
        have := Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * O.N)
        have h' : (v.2 : ℝ) ≤ (⌊2 * O.N⌋₊ : ℝ) := by exact_mod_cast hy2
        linarith
      have hceilA : 1 ≤ ⌈A⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
        (Nat.ceil_pos.mpr hA0))
      have hceilN : 1 ≤ ⌈O.N⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
        (Nat.ceil_pos.mpr hN0))
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, hcop, ?_, ?_, ?_, ?_, hlo, hhi, ?_⟩
      · rw [hAdef] at hceilA; omega
      · rw [hAdef]; exact hx2.trans (Nat.floor_le_floor (by nlinarith))
      · omega
      · exact hy2.trans (Nat.floor_le_floor (by linarith))
      · rw [le_div_iff₀ hA0]; linarith
      · rw [div_le_iff₀ hA0]; linarith
      · rw [le_div_iff₀ hN0]; linarith
      · rw [div_le_iff₀ hN0]; linarith
      · intro p hp
        by_cases hpt : p ∈ O.psT t
        · simp only [hu, hpt, ↓reduceIte, mul_one, mul_zero, add_zero]
          exact_mod_cast (psT_dvd hpt).trans hdv
        · simp only [hu, hpt, ↓reduceIte]
          have hpg : p ∈ O.psG g := (Finset.mem_union.mp hp).resolve_left hpt
          exact (Int.natCast_dvd_natCast.mpr (psG_dvd hpg)).trans hline
    have hcard := Finset.card_le_card hsub
    have hcount : (((O.Vt Dd t).filter (fun v => condW v (aProd g) w₂ w₁ ∧ a ≤ rV v ∧
        rV v ≤ b)).card : ℝ) ≤ (contaCor A O.N ps u 1 16 1 2 (loW a w₁ w₂) (hiW b w₁ w₂) : ℝ) := by
      unfold contaCor
      exact_mod_cast hcard
    have hlen : lenW a b w₁ w₂ = hiW b w₁ w₂ - loW a w₁ w₂ := by
      unfold lenW; exact max_eq_right (by linarith)
    calc (((O.Vt Dd t).filter (fun v => condW v (aProd g) w₂ w₁ ∧ a ≤ rV v ∧ rV v ≤ b)).card : ℝ)
        ≤ (contaCor A O.N ps u 1 16 1 2 (loW a w₁ w₂) (hiW b w₁ w₂) : ℝ) := hcount
      _ ≤ A * O.N * (16 - 1) * (2 - 1) * (hiW b w₁ w₂ - loW a w₁ w₂) * (6 / Real.pi ^ 2) *
            ∏ p ∈ ps, (1 / ((p : ℝ) + 1))
          + C * A * O.N * (∏ p ∈ ps, (p : ℝ)) ^ 5 * (min A O.N) ^ (-θ) := hcor
      _ = M₀ * lenW a b w₁ w₂ + E₀ := by rw [hlen, hM₀, hE₀]; ring
  unfold cntF
  rw [Finset.sum_product]
  calc ∑ w₁ ∈ W, ∑ v ∈ O.Vt Dd t,
        (if condW (w₁, v).2 (aProd g) w₂ (w₁, v).1 then (1 : ℝ) else 0) * indI a b (rV (w₁, v).2)
      ≤ ∑ w₁ ∈ W, (M₀ * lenW a b w₁ w₂ + E₀) := Finset.sum_le_sum hw
    _ = M₀ * ∑ w₁ ∈ W, lenW a b w₁ w₂ + W.card * E₀ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ M₀ * (33 * (b - a)) + W.card * E₀ := by
        gcongr; exact soma_sobreposicao W w₂ hab
    _ = 33 * M₀ * (b - a) + W.card * E₀ := by ring

/-! ## 6. A contagem dos estados ruins -/

open Classical in
theorem conta_ruins (hY : 0 < O.Y) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ}
    {t : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1))
    (hδ₁ : O.Y ^ (-(7 / 10 : ℝ)) < 1)
    (hδ₂ : ∀ I ∈ O.J.powerset, I.Nonempty → 100 * Real.exp (-lam O.α O.x (I.sup id)) < 1)
    (a : ℕ) (w₂ : ℤ) (W : Finset ℤ) {K E : ℝ}
    (hI : CotaIntervalo (W ×ˢ O.Vt Dd t)
      (fun p => if condW p.2 a w₂ p.1 then (1 : ℝ) else 0) (fun p => rV p.2) K E) :
    ∑ v ∈ O.Vt Dd t, (if O.bomR t (rV v) then (0 : ℝ) else 1) *
        ((W.filter (fun w₁ => condW v a w₂ w₁)).card : ℝ)
      ≤ K * (O.len1 t + O.len2 t) + E * (O.num1 t + O.num2 t) := by
  set q : ℤ × (ℕ × ℕ) → ℝ := fun p => if condW p.2 a w₂ p.1 then (1 : ℝ) else 0 with hq
  set ρ : ℤ × (ℕ × ℕ) → ℝ := fun p => rV p.2 with hρ
  have hq0 : ∀ p ∈ W ×ˢ O.Vt Dd t, 0 ≤ q p := fun p _ => by
    simp only [hq]; split_ifs <;> norm_num
  have e : ∑ v ∈ O.Vt Dd t, (if O.bomR t (rV v) then (0 : ℝ) else 1) *
      ((W.filter (fun w₁ => condW v a w₂ w₁)).card : ℝ)
      = cntF (W ×ˢ O.Vt Dd t) q ρ (fun r => if O.bomR t r then (0 : ℝ) else 1) := by
    unfold cntF
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    simp only [hq, hρ]
    ring
  rw [e]
  have hmono : cntF (W ×ˢ O.Vt Dd t) q ρ (fun r => if O.bomR t r then (0 : ℝ) else 1)
      ≤ cntF (W ×ˢ O.Vt Dd t) q ρ (fun r => O.maj1 t r + O.maj2 t r) := by
    refine cntF_mono hq0 fun p _ => ?_
    simp only [hρ]
    have hr0 := rV_nonneg p.2
    have hr1 := rV_le_one p.2
    have hm1 := maj1_nonneg t (rV p.2) (O := O)
    have hm2 := maj2_nonneg hV t (rV p.2)
    split_ifs with hb
    · linarith
    · exact domina_ruim hV ht hr0 hr1 hδ₁ hδ₂ hb
  have h1 := cntF_maj1 hI hY t
  have h2 := cntF_maj2 hI hV t
  rw [cntF_add] at hmono
  linarith

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.prod_ps_inv_le
#print axioms H1Lichtman.DadosOp.soma_inv_aProd
#print axioms H1Lichtman.DadosOp.pair_menos_pairA_le
#print axioms H1Lichtman.DadosOp.soma_Hmin_le
#print axioms H1Lichtman.DadosOp.cota_alvo
#print axioms H1Lichtman.DadosOp.conta_ruins
