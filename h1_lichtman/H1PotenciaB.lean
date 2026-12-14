/-
# Grandes valores do polinômio dos produtos de primos, pela potência r   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo faz o papel da primeira estimativa de
  (5.6) em Lü–Wang–Wu (arXiv 2610.20242, Lema 5.2, (5.7)–(5.8); Lichtman (8.6)) diretamente para o
  polinômio B(t) = Σ_{g ∈ G} a_g^{−it} dos produtos a_g de um primo de cada intervalo, sem extrair um
  primo: B^r é um polinômio de Dirichlet cujos coeficientes têm energia ≤ #G^r·r^{rk}, porque cada primo
  de B^r pertence a um só intervalo P_j.

DEFINIÇÕES
  bpol G t      = Σ_{g ∈ G} a_g^{−it}.
  coefR G r u   = #{(g₁, …, g_r) ∈ G^r : a_{g₁}⋯a_{g_r} = u}.
  suppR G r     = {a_{g₁}⋯a_{g_r}}.
  cotaB …       = 3·2(1 + log² M₀^r)(2(T+1) + 1 + 4M₀^r(1 + log M₀^r))·(#G)^r·r^{r·k} / (θY)^{2r}.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `en_prod`        : Π_i a_i^{−it} = (Π_i a_i)^{−it}.
  * `bpol_pow_dpol`  : B(t)^r = Σ_u coefR(u)·u^{−it}.
  * `fibra_le`       : G ⊆ Afam, x ≥ 1, J ⊆ [1, ∞) ⟹ #{y ∈ G^r : Π a_{y_i} = Π a_{x_i}} ≤ r^{r·#J}.
  * `energia_coefR`  : Σ_u coefR(u)² ≤ (#G)^r·r^{r·#J}.
  * `conta_grandesB` : pontos c(k) ∈ [k, k + 1] (|k| ≤ T) com |B(c(k))| ≥ θY ⟹ #𝓘 ≤ cotaB
                       (valor médio discreto de Harman no PaperLib, em três classes mod 3).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas; o valor médio discreto é teorema do PaperLib
    (`dirichletPoly_discrete_mean_value_bound`).
-/
import H1GrandesValores
import H1Familia
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

variable {α x : ℝ}

/-! ## 1. O polinômio e a sua potência -/

/-- `B(t) = Σ_{g ∈ G} a_g^{−it}`. -/
noncomputable def bpol {J : Finset ℕ} (G : Finset (J → ℕ)) (t : ℝ) : ℂ := ∑ g ∈ G, en (aProd g) t

theorem en_um (t : ℝ) : en 1 t = 1 := by
  unfold en; simp

theorem en_prod {ι : Type*} (s : Finset ι) (a : ι → ℕ) (ha : ∀ i ∈ s, 1 ≤ a i) (t : ℝ) :
    ∏ i ∈ s, en (a i) t = en (∏ i ∈ s, a i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [en_um]
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ih (fun j hj => ha j (mem_insert_of_mem hj))]
    have h1 : 1 ≤ a i := ha i (mem_insert_self i s)
    have h2 : 1 ≤ ∏ j ∈ s, a j := by
      have : 0 < ∏ j ∈ s, a j := prod_pos fun j hj => ha j (mem_insert_of_mem hj)
      omega
    exact en_mul h1 h2 t

/-- Coeficientes de `B^r`. -/
noncomputable def coefR {J : Finset ℕ} (G : Finset (J → ℕ)) (r : ℕ) (u : ℕ) : ℂ :=
  ((Fintype.piFinset (fun _ : Fin r => G)).filter (fun y => ∏ i, aProd (y i) = u)).card

/-- Suporte de `B^r`. -/
def suppR {J : Finset ℕ} (G : Finset (J → ℕ)) (r : ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun _ : Fin r => G)).image (fun y => ∏ i, aProd (y i))

theorem aProd_pos_de {J : Finset ℕ} {G : Finset (J → ℕ)} (hG : ∀ g ∈ G, g ∈ Afam α x J)
    {g : J → ℕ} (hg : g ∈ G) : 1 ≤ aProd g := aProd_pos (hG g hg)

theorem bpol_pow_dpol {J : Finset ℕ} {G : Finset (J → ℕ)} (hG : ∀ g ∈ G, g ∈ Afam α x J)
    (r : ℕ) (t : ℝ) :
    (bpol G t) ^ r = dpol (coefR G r) (suppR G r) t := by
  have h1 : (bpol G t) ^ r = ∏ _i : Fin r, bpol G t := by rw [Fin.prod_const]
  rw [h1]
  unfold bpol
  rw [prod_univ_sum]
  have h2 : ∀ y ∈ Fintype.piFinset (fun _ : Fin r => G),
      ∏ i, en (aProd (y i)) t = en (∏ i, aProd (y i)) t := by
    intro y hy
    rw [Fintype.mem_piFinset] at hy
    exact en_prod _ _ (fun i _ => aProd_pos_de hG (hy i)) t
  rw [sum_congr rfl h2]
  have hmaps : ∀ y ∈ Fintype.piFinset (fun _ : Fin r => G), (∏ i, aProd (y i)) ∈ suppR G r := by
    intro y hy
    unfold suppR
    exact mem_image.mpr ⟨y, hy, rfl⟩
  have h3 := (sum_fiberwise_of_maps_to (s := Fintype.piFinset (fun _ : Fin r => G))
    (t := suppR G r) (g := fun y => ∏ i, aProd (y i))
    (f := fun y => en (∏ i, aProd (y i)) t) hmaps).symm
  rw [h3]
  unfold dpol coefR
  refine sum_congr rfl fun u _ => ?_
  rw [sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2])]
  rw [sum_const, nsmul_eq_mul]

/-! ## 2. A energia dos coeficientes -/

/-- **Fibras de `B^r`**: cada primo de uma `r`-upla vem de um único intervalo. -/
theorem fibra_le (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) {G : Finset (J → ℕ)}
    (hG : ∀ g ∈ G, g ∈ Afam α x J) {r : ℕ} {y₀ : Fin r → (J → ℕ)}
    (hy₀ : y₀ ∈ Fintype.piFinset (fun _ : Fin r => G)) :
    ((Fintype.piFinset (fun _ : Fin r => G)).filter
        (fun y => ∏ i, aProd (y i) = ∏ i, aProd (y₀ i))).card ≤ r ^ (r * J.card) := by
  classical
  set V : Finset (Fin r → (J → ℕ)) := Fintype.piFinset (fun _ : Fin r =>
    Fintype.piFinset (fun j : J => (univ : Finset (Fin r)).image (fun l => y₀ l j))) with hV
  have hsub : (Fintype.piFinset (fun _ : Fin r => G)).filter
      (fun y => ∏ i, aProd (y i) = ∏ i, aProd (y₀ i)) ⊆ V := by
    intro y hy
    rw [mem_filter, Fintype.mem_piFinset] at hy
    rw [hV, Fintype.mem_piFinset]
    intro i
    rw [Fintype.mem_piFinset]
    intro j
    rw [mem_image]
    have hyA : y i ∈ Afam α x J := hG _ (hy.1 i)
    have hpP : y i j ∈ Pint α x j := mem_Afam.mp hyA j
    have hp : (y i j).Prime := prime_of_mem_Pint hpP
    -- y i j divide o produto de y₀
    have hd1 : y i j ∣ aProd (y i) := Finset.dvd_prod_of_mem _ (mem_univ j)
    have hd2 : aProd (y i) ∣ ∏ l, aProd (y l) := Finset.dvd_prod_of_mem _ (mem_univ i)
    have hd3 : y i j ∣ ∏ l, aProd (y₀ l) := hy.2 ▸ hd1.trans hd2
    obtain ⟨l, -, hl⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).mp hd3
    have hy₀A : y₀ l ∈ Afam α x J := hG _ ((Fintype.mem_piFinset.mp hy₀) l)
    obtain ⟨j', hj', -⟩ := primo_de_aProd hy₀A hp hl
    refine ⟨l, mem_univ l, ?_⟩
    -- j' = j pelos intervalos disjuntos
    have hjj : j' = j := by
      by_contra hne
      have hne' : (j' : ℕ) ≠ j := fun h => hne (Subtype.ext h)
      have hd := Pint_disjoint hx (hJ1 j' j'.2) (hJ1 j j.2) hne' (α := α)
      have h1 : y i j ∈ Pint α x j' := by rw [hj']; exact mem_Afam.mp hy₀A j'
      exact Finset.disjoint_left.mp hd h1 hpP
    rw [hjj] at hj'
    exact hj'.symm
  refine (card_le_card hsub).trans ?_
  rw [hV, Fintype.card_piFinset]
  calc ∏ _i : Fin r, (Fintype.piFinset (fun j : J =>
          (univ : Finset (Fin r)).image (fun l => y₀ l j))).card
      ≤ ∏ _i : Fin r, r ^ J.card := by
        apply prod_le_prod'
        intro i _
        rw [Fintype.card_piFinset]
        calc ∏ j : J, ((univ : Finset (Fin r)).image (fun l => y₀ l j)).card
            ≤ ∏ _j : J, r := by
              apply prod_le_prod'
              intro j _
              exact (card_image_le).trans (by simp)
          _ = r ^ J.card := by rw [prod_const, card_univ, Fintype.card_coe]
    _ = r ^ (r * J.card) := by
        rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-- **Energia dos coeficientes de `B^r`.** -/
theorem energia_coefR (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) {G : Finset (J → ℕ)}
    (hG : ∀ g ∈ G, g ∈ Afam α x J) (r : ℕ) :
    ∑ u ∈ suppR G r, ‖coefR G r u‖ ^ 2 ≤ (G.card : ℝ) ^ r * (r : ℝ) ^ (r * J.card) := by
  classical
  set φ : (Fin r → (J → ℕ)) → ℕ := fun y => ∏ i, aProd (y i) with hφ
  set P := Fintype.piFinset (fun _ : Fin r => G) with hP
  have hc : ∀ u, ‖coefR G r u‖ = ((P.filter (fun y => φ y = u)).card : ℝ) := by
    intro u; unfold coefR; rw [Complex.norm_natCast]
  simp_rw [hc]
  -- Σ_u c_u² = Σ_y c_{φ y}
  have e : ∑ u ∈ suppR G r, ((P.filter (fun y => φ y = u)).card : ℝ) ^ 2
      = ∑ y ∈ P, ((P.filter (fun y' => φ y' = φ y)).card : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (s := P) (t := suppR G r) (g := φ)
      (fun y hy => mem_image_of_mem _ hy)]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2]), sum_const, nsmul_eq_mul, sq]
  rw [e]
  calc ∑ y ∈ P, ((P.filter (fun y' => φ y' = φ y)).card : ℝ)
      ≤ ∑ _y ∈ P, ((r ^ (r * J.card) : ℕ) : ℝ) := by
        apply sum_le_sum
        intro y hy
        exact_mod_cast fibra_le hx hJ1 hG hy
    _ = (G.card : ℝ) ^ r * (r : ℝ) ^ (r * J.card) := by
        rw [sum_const, nsmul_eq_mul, hP, Fintype.card_piFinset, prod_const, card_univ,
          Fintype.card_fin]
        push_cast; ring

/-! ## 3. Contagem dos grandes valores de B -/

theorem suppR_sub {J : Finset ℕ} {G : Finset (J → ℕ)} (hG : ∀ g ∈ G, g ∈ Afam α x J)
    {M₀ : ℕ} (hM : ∀ g ∈ G, aProd g ≤ M₀) (r : ℕ) : suppR G r ⊆ Icc 1 (M₀ ^ r) := by
  intro u hu
  unfold suppR at hu
  rw [mem_image] at hu
  obtain ⟨y, hy, rfl⟩ := hu
  rw [Fintype.mem_piFinset] at hy
  rw [mem_Icc]
  constructor
  · have : 0 < ∏ i, aProd (y i) := prod_pos fun i _ => aProd_pos_de hG (hy i)
    omega
  · calc ∏ i, aProd (y i) ≤ ∏ _i : Fin r, M₀ := prod_le_prod' fun i _ => hM _ (hy i)
      _ = M₀ ^ r := by rw [prod_const, card_univ, Fintype.card_fin]

/-- A cota da contagem. -/
noncomputable def cotaB (r : ℕ) (θ Y T : ℝ) (M₀ cG k : ℕ) : ℝ :=
  3 * (2 * (1 + (Real.log ((M₀ ^ r : ℕ) : ℝ)) ^ 2) *
      (2 * (T + 1) + 1 + 4 * ((M₀ ^ r : ℕ) : ℝ) * (1 + Real.log ((M₀ ^ r : ℕ) : ℝ))) *
      ((cG : ℝ) ^ r * (r : ℝ) ^ (r * k))) / (θ * Y) ^ (2 * r)

/-- **Contagem dos intervalos onde B é grande.** -/
theorem conta_grandesB (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j)
    {G : Finset (J → ℕ)} (hG : ∀ g ∈ G, g ∈ Afam α x J) {M₀ : ℕ} (hM0 : 1 ≤ M₀)
    (hM : ∀ g ∈ G, aProd g ≤ M₀) {r : ℕ} (hr : 1 ≤ r) {θ Y T : ℝ} (hθY : 0 < θ * Y)
    (hT : 1 ≤ T) (𝓘 : Finset ℤ) (h𝓘 : ∀ k ∈ 𝓘, |(k : ℝ)| ≤ T)
    (c : ℤ → ℝ) (hc : ∀ k ∈ 𝓘, (k : ℝ) ≤ c k ∧ c k ≤ k + 1)
    (hgr : ∀ k ∈ 𝓘, θ * Y ≤ ‖bpol G (c k)‖) :
    (𝓘.card : ℝ) ≤ cotaB r θ Y T M₀ G.card J.card := by
  classical
  set N₀ : ℕ := M₀ ^ r with hN₀
  have hN₀1 : 1 ≤ N₀ := Nat.one_le_pow _ _ hM0
  have hsupp := suppR_sub hG hM r
  have hE := energia_coefR hx hJ1 hG r
  set Bd : ℝ := 2 * (1 + (Real.log (N₀ : ℝ)) ^ 2) *
      (2 * (T + 1) + 1 + 4 * (N₀ : ℝ) * (1 + Real.log (N₀ : ℝ))) *
      ((G.card : ℝ) ^ r * (r : ℝ) ^ (r * J.card)) with hBd
  have hpow : 0 < (θ * Y) ^ (2 * r) := pow_pos hθY _
  have hclasse : ∀ j ∈ range 3,
      ((𝓘.filter (fun k => (k % 3).toNat = j)).card : ℝ) * (θ * Y) ^ (2 * r) ≤ Bd := by
    intro j _
    set C := 𝓘.filter (fun k => (k % 3).toNat = j) with hC
    have hsep := classe3 𝓘 c hc j
    have hinj : Set.InjOn c C := by
      intro k hk k' hk' h
      by_contra hne
      have := hsep k hk k' hk' hne
      rw [h, sub_self, abs_zero] at this; linarith
    rw [← card_image_of_injOn hinj]
    set 𝒯 := C.image c with h𝒯
    have hws : PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues.IsWellSpaced 1 𝒯 := by
      intro t₁ ht₁ t₂ ht₂ hne
      rw [h𝒯, mem_image] at ht₁ ht₂
      obtain ⟨k, hk, rfl⟩ := ht₁
      obtain ⟨k', hk', rfl⟩ := ht₂
      have hkk : k ≠ k' := by intro h; exact hne (by rw [h])
      have := hsep k hk k' hk' hkk
      linarith
    have hsub : ∀ t ∈ 𝒯, |t| ≤ T + 1 := by
      intro t ht
      rw [h𝒯, mem_image] at ht
      obtain ⟨k, hk, rfl⟩ := ht
      have hkT := h𝓘 k (mem_filter.mp hk).1
      have hck := hc k (mem_filter.mp hk).1
      rw [abs_le] at hkT ⊢
      constructor <;> linarith
    have hMV := PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues.dirichletPoly_discrete_mean_value_bound
      (coefR G r) hN₀1 hsupp (by linarith : (0 : ℝ) ≤ T + 1) hws hsub
    -- cada ponto contribui ≥ (θY)^{2r}
    have hlow : (𝒯.card : ℝ) * (θ * Y) ^ (2 * r)
        ≤ ∑ t ∈ 𝒯, ‖PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues.dirichletPoly
            (coefR G r) (suppR G r) t‖ ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro t ht
      rw [← dpol_eq_harman, ← bpol_pow_dpol hG, norm_pow, ← pow_mul, mul_comm 2 r, pow_mul,
        pow_mul]
      rw [h𝒯, mem_image] at ht
      obtain ⟨k, hk, rfl⟩ := ht
      have h1 := hgr k (mem_filter.mp hk).1
      exact pow_le_pow_left₀ (pow_nonneg hθY.le _) (pow_le_pow_left₀ hθY.le h1 r) 2
    have hEn : ∑ n ∈ suppR G r, ‖coefR G r n‖ ^ 2 ≤ (G.card : ℝ) ^ r * (r : ℝ) ^ (r * J.card) := hE
    have hfac : 0 ≤ 2 * (1 + (Real.log (N₀ : ℝ)) ^ 2) *
        (2 * (T + 1) + 1 + 4 * (N₀ : ℝ) * (1 + Real.log (N₀ : ℝ))) := by
      have : 0 ≤ Real.log (N₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hN₀1)
      positivity
    calc (𝒯.card : ℝ) * (θ * Y) ^ (2 * r) ≤ _ := hlow
      _ ≤ _ := hMV
      _ ≤ Bd := by rw [hBd]; exact mul_le_mul_of_nonneg_left hEn hfac
  rw [card_classes 𝓘]
  push_cast
  have hsum : (∑ j ∈ range 3, ((𝓘.filter (fun k => (k % 3).toNat = j)).card : ℝ)) * (θ * Y) ^ (2 * r)
      ≤ 3 * Bd := by
    rw [sum_mul]
    calc ∑ j ∈ range 3, ((𝓘.filter (fun k => (k % 3).toNat = j)).card : ℝ) * (θ * Y) ^ (2 * r)
        ≤ ∑ _j ∈ range 3, Bd := sum_le_sum hclasse
      _ = 3 * Bd := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  rw [cotaB, le_div_iff₀ hpow]
  rw [hBd, hN₀] at hsum
  linarith

end H1Lichtman

#print axioms H1Lichtman.bpol_pow_dpol
#print axioms H1Lichtman.fibra_le
#print axioms H1Lichtman.energia_coefR
#print axioms H1Lichtman.conta_grandesB
