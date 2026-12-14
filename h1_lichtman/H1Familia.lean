/-
# A família ativa 𝒜 de Lichtman: produtos a_f   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean". Este arquivo: os fatos sobre os produtos a_f = ∏_{j∈J} f(j)
  (um primo de cada intervalo ativo P_j) usados no Lema 6.2 e no Lema 9.2 de Lichtman (arXiv 2611.28392).

DEFINIÇÕES
  Afam α x J, aProd f, Pint α x j, lam α x j  (cota_vazamento/VazamentoRamare.lean).
  primosAtivos α x J = ⋃_{j ∈ J} P_j  (o 𝒫₀ de Lichtman).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado: x ≥ 1, índices ≥ 1, λ_j ≥ ln 2)
  * `aProd_inj`        : f ↦ a_f é injetiva em Afam.
  * `aProd_impar`, `aProd_ge_tres`, `aProd_pos` : a_f é ímpar, ≥ 3 (J ≠ ∅) e ≥ 1.
  * `card_Afam_le`     : #{f : a_f ≤ T} ≤ T.
  * `card_Afam_dvd_le` : #{f : p | a_f, a_f ≤ T} ≤ T/p.
  * `primo_de_aProd`   : todo primo p | a_f é f(j) para algum j, e está em 𝒫₀.
  * `card_pares_comuns`: #{(f, g) : mdc(a_f, a_g) > 1, a_f, a_g ≤ T} ≤ Σ_{p ∈ 𝒫₀} (T/p)².
  * `fator_de_nao_coprimo` : mdc(a_g, s) > 1 ⟹ g(j) | s para algum j.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * são condições de tamanho sobre x e os índices; a cota final as obtém para x grande.
-/
import H1Nucleos
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

variable {α x : ℝ}

/-- `aProd` é injetiva em `Afam`. -/
theorem aProd_inj (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) {f g : J → ℕ}
    (hf : f ∈ Afam α x J) (hg : g ∈ Afam α x J) (h : aProd f = aProd g) : f = g := by
  funext j
  have hpj : (f j).Prime := prime_of_mem_Pint (mem_Afam.mp hf j)
  have hdvd : f j ∣ aProd g := h ▸ (Finset.dvd_prod_of_mem f (Finset.mem_univ j))
  unfold aProd at hdvd
  obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hpj) _).mp hdvd
  have hgi : (g i).Prime := prime_of_mem_Pint (mem_Afam.mp hg i)
  have heq : f j = g i := (Nat.prime_dvd_prime_iff_eq hpj hgi).mp hi
  by_cases hij : (i : ℕ) = j
  · have : i = j := Subtype.ext hij
    rw [heq, this]
  · exfalso
    have hd := Pint_disjoint hx (hJ1 i i.2) (hJ1 j j.2) hij (α := α)
    have h1 := mem_Afam.mp hg i
    have h2 := mem_Afam.mp hf j
    rw [heq] at h2
    exact Finset.disjoint_left.mp hd h1 h2

theorem primo_Pint_gt_two {j p : ℕ} (hlam : Real.log 2 ≤ lam α x j) (hp : p ∈ Pint α x j) :
    2 < p := by
  have h := (mem_Pint.mp hp).2.1
  have h2 : (2 : ℝ) ≤ Real.exp (lam α x j) := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (lam α x j) := Real.exp_le_exp.mpr hlam
  exact_mod_cast (lt_of_le_of_lt h2 h)

theorem aProd_impar {J : Finset ℕ} (hlam : ∀ j ∈ J, Real.log 2 ≤ lam α x j) {f : J → ℕ}
    (hf : f ∈ Afam α x J) : Odd (aProd f) := by
  unfold aProd
  refine Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one ?_
  intro j _
  have hp := mem_Afam.mp hf j
  exact (prime_of_mem_Pint hp).odd_of_ne_two (ne_of_gt (primo_Pint_gt_two (hlam j j.2) hp))

theorem aProd_pos {J : Finset ℕ} {f : J → ℕ} (hf : f ∈ Afam α x J) : 0 < aProd f := by
  unfold aProd
  exact Finset.prod_pos fun j _ => (prime_of_mem_Pint (mem_Afam.mp hf j)).pos

theorem aProd_ge_tres {J : Finset ℕ} (hJ : J.Nonempty) (hlam : ∀ j ∈ J, Real.log 2 ≤ lam α x j)
    {f : J → ℕ} (hf : f ∈ Afam α x J) : 3 ≤ aProd f := by
  obtain ⟨j₀, hj₀⟩ := hJ
  have h3 : 3 ≤ f ⟨j₀, hj₀⟩ := primo_Pint_gt_two (hlam j₀ hj₀) (mem_Afam.mp hf ⟨j₀, hj₀⟩)
  have hle : f ⟨j₀, hj₀⟩ ≤ aProd f := by
    unfold aProd
    exact Finset.single_le_prod' (fun j _ => (prime_of_mem_Pint (mem_Afam.mp hf j)).one_lt.le)
      (Finset.mem_univ _)
  omega

/-- `#{f : a_f ≤ T} ≤ T`. -/
theorem card_Afam_le (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) (T : ℕ) :
    ((Afam α x J).filter (fun f => aProd f ≤ T)).card ≤ T := by
  have hinj : Set.InjOn aProd ((Afam α x J).filter (fun f => aProd f ≤ T) : Set (J → ℕ)) := by
    intro f hf g hg h
    exact aProd_inj hx hJ1 (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hg).1 h
  rw [← Finset.card_image_of_injOn hinj]
  calc ((Finset.filter (fun f => aProd f ≤ T) (Afam α x J)).image aProd).card
      ≤ (Finset.Icc 1 T).card := by
        apply Finset.card_le_card
        intro a ha
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hfA, hfT⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_Icc.mpr ⟨aProd_pos hfA, hfT⟩
    _ = T := by simp

/-- `#{f : p | a_f, a_f ≤ T} ≤ T/p`. -/
theorem card_Afam_dvd_le (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) (T : ℕ) {p : ℕ}
    (hp : 0 < p) :
    ((Afam α x J).filter (fun f => p ∣ aProd f ∧ aProd f ≤ T)).card ≤ T / p := by
  set S := (Afam α x J).filter (fun f => p ∣ aProd f ∧ aProd f ≤ T)
  have hinj : Set.InjOn (fun f => aProd f / p) (S : Set (J → ℕ)) := by
    intro f hf g hg h
    obtain ⟨hfA, hfp, -⟩ := Finset.mem_filter.mp hf
    obtain ⟨hgA, hgp, -⟩ := Finset.mem_filter.mp hg
    simp only at h
    have : aProd f = aProd g := by
      rw [← Nat.div_mul_cancel hfp, ← Nat.div_mul_cancel hgp, h]
    exact aProd_inj hx hJ1 hfA hgA this
  rw [← Finset.card_image_of_injOn hinj]
  calc (S.image (fun f => aProd f / p)).card ≤ (Finset.Icc 1 (T / p)).card := by
        apply Finset.card_le_card
        intro c hc
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hfA, hfp, hfT⟩ := Finset.mem_filter.mp hf
        refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hfT⟩
        exact Nat.div_pos (Nat.le_of_dvd (aProd_pos hfA) hfp) hp
    _ = T / p := by simp

/-- Os primos ativos `𝒫₀ = ⋃_{j ∈ J} P_j`. -/
noncomputable def primosAtivos (α x : ℝ) (J : Finset ℕ) : Finset ℕ := J.biUnion (fun j => Pint α x j)

/-- Todo primo que divide `a_f` é um dos `f(j)`, e está em `𝒫₀`. -/
theorem primo_de_aProd {J : Finset ℕ} {f : J → ℕ} (hf : f ∈ Afam α x J) {p : ℕ} (hp : p.Prime)
    (hpd : p ∣ aProd f) : ∃ j : J, p = f j ∧ p ∈ primosAtivos α x J := by
  unfold aProd at hpd
  obtain ⟨j, -, hj⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).mp hpd
  have hfj := mem_Afam.mp hf j
  have heq : p = f j := (Nat.prime_dvd_prime_iff_eq hp (prime_of_mem_Pint hfj)).mp hj
  refine ⟨j, heq, ?_⟩
  unfold primosAtivos
  exact Finset.mem_biUnion.mpr ⟨j, j.2, heq ▸ hfj⟩

theorem card_pares_comuns (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) (T : ℕ) :
    (((Afam α x J ×ˢ Afam α x J).filter (fun fg => ¬ Nat.Coprime (aProd fg.1) (aProd fg.2)
        ∧ aProd fg.1 ≤ T ∧ aProd fg.2 ≤ T)).card : ℝ)
      ≤ ∑ p ∈ primosAtivos α x J, ((T / p : ℕ) : ℝ) ^ 2 := by
  set A : ℕ → Finset (J → ℕ) := fun p => (Afam α x J).filter (fun f => p ∣ aProd f ∧ aProd f ≤ T)
  have hsub : (Afam α x J ×ˢ Afam α x J).filter (fun fg => ¬ Nat.Coprime (aProd fg.1) (aProd fg.2)
        ∧ aProd fg.1 ≤ T ∧ aProd fg.2 ≤ T)
      ⊆ (primosAtivos α x J).biUnion (fun p => A p ×ˢ A p) := by
    intro fg hfg
    obtain ⟨hmem, hnc, hT1, hT2⟩ := Finset.mem_filter.mp hfg
    obtain ⟨hf, hg⟩ := Finset.mem_product.mp hmem
    obtain ⟨p, hp, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    obtain ⟨j, -, hpP⟩ := primo_de_aProd hf hp hp1
    refine Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨hf, hp1, hT1⟩
    · exact Finset.mem_filter.mpr ⟨hg, hp2, hT2⟩
  have hpos : ∀ p ∈ primosAtivos α x J, 0 < p := by
    intro p hp
    unfold primosAtivos at hp
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hp
    exact (prime_of_mem_Pint hj).pos
  calc (((Afam α x J ×ˢ Afam α x J).filter (fun fg => ¬ Nat.Coprime (aProd fg.1) (aProd fg.2)
        ∧ aProd fg.1 ≤ T ∧ aProd fg.2 ≤ T)).card : ℝ)
      ≤ (((primosAtivos α x J).biUnion (fun p => A p ×ˢ A p)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ p ∈ primosAtivos α x J, ((A p ×ˢ A p).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p ∈ primosAtivos α x J, ((T / p : ℕ) : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.card_product]
        have h := card_Afam_dvd_le hx hJ1 T (hpos p hp) (α := α)
        have h' : ((A p).card : ℝ) ≤ ((T / p : ℕ) : ℝ) := by exact_mod_cast h
        push_cast
        rw [sq]
        exact mul_le_mul h' h' (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `mdc(a_g, s) > 1 ⟹ g(j) | s` para algum `j`. -/
theorem fator_de_nao_coprimo {J : Finset ℕ} {g : J → ℕ} (hg : g ∈ Afam α x J) {s : ℕ}
    (h : ¬ Nat.Coprime (aProd g) s) : ∃ j : J, g j ∣ s := by
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨j, heq, -⟩ := primo_de_aProd hg hp hp1
  exact ⟨j, heq ▸ hp2⟩

end H1Lichtman

#print axioms H1Lichtman.aProd_inj
#print axioms H1Lichtman.aProd_impar
#print axioms H1Lichtman.aProd_ge_tres
#print axioms H1Lichtman.card_Afam_le
#print axioms H1Lichtman.card_Afam_dvd_le
#print axioms H1Lichtman.card_pares_comuns
#print axioms H1Lichtman.fator_de_nao_coprimo
