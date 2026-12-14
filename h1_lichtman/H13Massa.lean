/-
# A ponte (9.12) de Lichtman: a massa auxiliar e o suporte primitivo   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1.3 em lean" e "continue a etapa 1.3". Este arquivo: a segunda
  metade da identidade exata (9.12) de Lichtman (arXiv 2611.28392), no deslocamento 2: a soma das
  configurações é a soma (9.4) com cada termo multiplicado pela massa dos primos auxiliares
  coprimos a a·b·n·s.

DEFINIÇÕES (O : DadosOp)
  Pfora i N = {p ∈ 𝒫_i : p ∤ N}.
  Maux N    = ∏_{i ∈ J} massa(Pfora i N, w_i, nA)
            = Σ sobre as tuplas ordenadas de nA primos distintos de cada 𝒫_i, todos ∤ N, de ∏ w_i(p)
              (a soma auxiliar de (9.12) com o fator (J!)^k absorvido).
  SminAux   = Σ_{f,g, (a_f, a_g) = 1} Σ_{P,P', (a_g, s) = (a_f, n) = 1} pp·H^min·Maux(a_f a_g n s)
              (o lado direito de (9.12), sem V⁻²).
  HipSup O  : x ≥ 1, índices ≥ 1, J ≠ ∅, 9Y ≤ z, todo primo de 𝒫_i é ≤ z.

O QUE ESTÁ PROVADO
  * `igual_de_dvd_aProd` : p ∈ 𝒫_i e p | a_g ⟹ p = g i  (intervalos disjuntos).
  * `ex_igual_de_nao_coprimo` : (a_f, a_g) > 1 ⟹ f i = g i para algum i.
  * `cop_m_s`, `cop_r_n` : no suporte de pp·H^min (com (a_f,a_g) = 1, (a_g,s) = 1, resp.
        (a_f,n) = 1), (m, s) = 1 e (r, n) = 1 — o argumento de Lichtman antes de (9.7):
        p | (m, s) ⟹ p > z e p | t com |t| < 9Y ≤ z, logo t = 0, e t = 0 contradiz (a_g, s) = 1.
  * `prod_wP` : ∏_i ∏_l w_i(dt i l) = 1/(V^{nA}·prodTup dt).
  * `soma_dt_termoD` : Σ_{dt} termoD(dt, g, f, P, P') = [(a_f,a_g) = 1][(a_g,s) = (a_f,n) = 1]·
        pp·H^min·Maux(a_f a_g n s).
  * `somaConf_eq_SminAux` : Σ_{c ∈ confs} termoD c = SminAux.
  * `ponte_912` : com d < 2^E para todo dt, somaDiadica E = SminAux   (a identidade (9.12)).

HIPÓTESES (não provadas aqui)
  * `HipCaixa O`, `HipSup O` e d < 2^E: condições de tamanho.

DE ONDE VÊM AS HIPÓTESES
  * são as condições de Lichtman (3.1), (6.1)–(6.2), (6.9) e Y = o(z) antes de (9.7).
-/
import H13Diadico
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable (O : DadosOp)

/-- Os primos de `𝒫_i` que não dividem `N`. -/
noncomputable def Pfora (i : ℕ) (Nn : ℕ) : Finset ℕ :=
  (Pint O.α O.x i).filter (fun p => ¬ p ∣ Nn)

/-- A massa auxiliar de (9.12). -/
noncomputable def Maux (Nn : ℕ) : ℝ := ∏ i : O.J, massa (O.Pfora i Nn) (O.wP i) O.nA

/-- O lado direito de (9.12), sem `V⁻²`. -/
noncomputable def SminAux : ℂ :=
  ∑ f ∈ Afam O.α O.x O.J, ∑ g ∈ Afam O.α O.x O.J,
    if Nat.Coprime (aProd f) (aProd g) then
      ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa,
        (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then
          O.pp f g P P' * O.hmin f g P P' * (O.Maux (aProd f * aProd g * P.2 * P'.2) : ℂ)
        else 0)
    else 0

/-- Hipóteses de suporte. -/
structure HipSup : Prop where
  hx : 1 ≤ O.x
  hJ1 : ∀ j ∈ O.J, 1 ≤ j
  hJne : O.J.Nonempty
  hYz : 9 * O.Y ≤ zz O.ζ O.x
  hPz : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, (p : ℝ) ≤ zz O.ζ O.x

variable {O}

/-! ## 1. Primos das famílias -/

theorem igual_de_dvd_aProd (HS : O.HipSup) {g : O.J → ℕ} (hg : g ∈ Afam O.α O.x O.J) {i : O.J}
    {p : ℕ} (hp : p ∈ Pint O.α O.x i) (hpd : p ∣ aProd g) : p = g i := by
  obtain ⟨j, hj, -⟩ := primo_de_aProd hg (prime_of_mem_Pint hp) hpd
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [hj, Subtype.ext hij]
  · exfalso
    have hdisj := Pint_disjoint (α := O.α) HS.hx (HS.hJ1 i i.2) (HS.hJ1 j j.2) hij
    have hpj : p ∈ Pint O.α O.x j := hj ▸ mem_Afam.mp hg j
    exact Finset.disjoint_left.mp hdisj hp hpj

theorem ex_igual_de_nao_coprimo (HS : O.HipSup) {f g : O.J → ℕ} (hf : f ∈ Afam O.α O.x O.J)
    (hg : g ∈ Afam O.α O.x O.J) (h : ¬ Nat.Coprime (aProd f) (aProd g)) : ∃ i, f i = g i := by
  obtain ⟨p, hp, hpf, hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨j, hj, -⟩ := primo_de_aProd hf hp hpf
  have hpj : p ∈ Pint O.α O.x j := hj ▸ mem_Afam.mp hf j
  exact ⟨j, hj ▸ igual_de_dvd_aProd HS hg hpj hpg⟩

theorem dif_de_coprimo {f g : O.J → ℕ} (hf : f ∈ Afam O.α O.x O.J)
    (h : Nat.Coprime (aProd f) (aProd g)) (i : O.J) : f i ≠ g i := by
  intro he
  have hp := prime_of_mem_Pint (mem_Afam.mp hf i)
  have h1 : f i ∣ aProd f := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  have h2 : f i ∣ aProd g := he ▸ Finset.dvd_prod_of_mem g (Finset.mem_univ i)
  have h3 : f i ∣ Nat.gcd (aProd f) (aProd g) := Nat.dvd_gcd h1 h2
  rw [Nat.Coprime.gcd_eq_one h] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

theorem aProd_ge_dois (HS : O.HipSup) {g : O.J → ℕ} (hg : g ∈ Afam O.α O.x O.J) :
    2 ≤ aProd g := by
  obtain ⟨j₀, hj₀⟩ := HS.hJne
  have hp := prime_of_mem_Pint (mem_Afam.mp hg ⟨j₀, hj₀⟩)
  have hd : g ⟨j₀, hj₀⟩ ∣ aProd g := Finset.dvd_prod_of_mem g (Finset.mem_univ _)
  exact hp.two_le.trans (Nat.le_of_dvd (aProd_pos hg) hd)

/-- Os primos de `a_g` são `≤ z`, logo `a_g` é coprimo a todo número `z`-áspero. -/
theorem coprimo_aspero (HS : O.HipSup) {g : O.J → ℕ} (hg : g ∈ Afam O.α O.x O.J) {r : ℕ}
    (hr : aspero (zz O.ζ O.x) r) : Nat.Coprime (aProd g) r := by
  by_contra h
  obtain ⟨q, hq, hqg, hqr⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨j, hj, -⟩ := primo_de_aProd hg hq hqg
  have hle : (q : ℝ) ≤ zz O.ζ O.x := HS.hPz j j.2 q (hj ▸ mem_Afam.mp hg j)
  have hlt : zz O.ζ O.x < q := hr.2 q (Nat.mem_primeFactors.mpr ⟨hq, hqr, hr.1⟩)
  linarith

theorem aspero_de_nuZ {z : ℝ} {m : ℕ} (h : nuZ z m ≠ 0) : aspero z m := by
  by_contra ha
  apply h
  rw [nuZ_apply, Rz_apply, if_neg ha, mul_zero]

theorem abs_lt_de_Hmin {L A₀ Y : ℝ} (hY : 0 < Y) {t a b : ℤ} (h : Hmin L A₀ Y t a b ≠ 0) :
    |(t : ℝ)| < 9 * Y := by
  by_contra hc
  push Not at hc
  apply h
  unfold Hmin
  have : 9 ≤ |(t : ℝ) / Y| := by
    rw [abs_div, abs_of_pos hY, le_div_iff₀ hY]; linarith
  rw [psi1_eq_zero this]; simp

/-! ## 2. O suporte é primitivo -/

theorem t_zero_de_primo (H : O.HipCaixa) (HS : O.HipSup) {f g : O.J → ℕ} {P P' : ℕ × ℕ}
    (hh : O.hmin f g P P' ≠ 0) {p : ℕ} (hpz : zz O.ζ O.x < p)
    (hpt : (p : ℤ) ∣ O.tdet f g P P') : O.tdet f g P P' = 0 := by
  have h9 := abs_lt_de_Hmin H.hY hh
  have hlt : |O.tdet f g P P'| < (p : ℤ) := by
    have : |((O.tdet f g P P' : ℤ) : ℝ)| < (p : ℝ) := by linarith [HS.hYz]
    exact_mod_cast this
  exact Int.eq_zero_of_abs_lt_dvd hpt hlt

theorem eq_de_tdet_zero {f g : O.J → ℕ} {P P' : ℕ × ℕ} (h : O.tdet f g P P' = 0) :
    aProd g * (P.1 * P.2) = aProd f * (P'.1 * P'.2) := by
  unfold Dados.tdet at h
  have : ((aProd g * (P.1 * P.2) : ℕ) : ℤ) = ((aProd f * (P'.1 * P'.2) : ℕ) : ℤ) := by
    push_cast; push_cast at h; linarith
  exact_mod_cast this

/-- **No suporte, `(m, s) = 1`.** -/
theorem cop_m_s (H : O.HipCaixa) (HS : O.HipSup) {f g : O.J → ℕ} (hf : f ∈ Afam O.α O.x O.J)
    (hg : g ∈ Afam O.α O.x O.J) (hfg : Nat.Coprime (aProd f) (aProd g)) {P P' : ℕ × ℕ}
    (hgs : Nat.Coprime (aProd g) P'.2) (hpp : O.pp f g P P' ≠ 0) (hh : O.hmin f g P P' ≠ 0) :
    Nat.Coprime P.1 P'.2 := by
  obtain ⟨hpf, hpg⟩ := pp_ne_zero hpp
  have hm : aspero (zz O.ζ O.x) P.1 := by
    refine aspero_de_nuZ fun h0 => hpf ?_
    unfold Dados.peso; rw [h0]; ring
  have hr : aspero (zz O.ζ O.x) P'.1 := by
    refine aspero_de_nuZ fun h0 => hpg ?_
    unfold Dados.peso; rw [h0]; ring
  by_contra hnc
  obtain ⟨p, hp, hpm, hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hpz : zz O.ζ O.x < p := hm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.1⟩)
  have hpt : (p : ℤ) ∣ O.tdet f g P P' := by
    unfold Dados.tdet
    apply dvd_sub
    · exact Dvd.dvd.mul_left (by exact_mod_cast Dvd.dvd.mul_right hpm P.2) _
    · exact Dvd.dvd.mul_left (by exact_mod_cast Dvd.dvd.mul_left hps P'.1) _
  have ht := eq_de_tdet_zero (t_zero_de_primo H HS hh hpz hpt)
  have h1 : aProd g ∣ aProd f * (P'.1 * P'.2) := ⟨P.1 * P.2, ht.symm⟩
  have h2 : aProd g ∣ P'.1 * P'.2 := hfg.symm.dvd_of_dvd_mul_left h1
  have h3 : aProd g ∣ P'.2 := (coprimo_aspero HS hg hr).dvd_of_dvd_mul_left h2
  have h4 := hgs.eq_one_of_dvd h3
  have := aProd_ge_dois HS hg
  omega

/-- **No suporte, `(r, n) = 1`.** -/
theorem cop_r_n (H : O.HipCaixa) (HS : O.HipSup) {f g : O.J → ℕ} (hf : f ∈ Afam O.α O.x O.J)
    (hg : g ∈ Afam O.α O.x O.J) (hfg : Nat.Coprime (aProd f) (aProd g)) {P P' : ℕ × ℕ}
    (hfn : Nat.Coprime (aProd f) P.2) (hpp : O.pp f g P P' ≠ 0) (hh : O.hmin f g P P' ≠ 0) :
    Nat.Coprime P'.1 P.2 := by
  obtain ⟨hpf, hpg⟩ := pp_ne_zero hpp
  have hm : aspero (zz O.ζ O.x) P.1 := by
    refine aspero_de_nuZ fun h0 => hpf ?_
    unfold Dados.peso; rw [h0]; ring
  have hr : aspero (zz O.ζ O.x) P'.1 := by
    refine aspero_de_nuZ fun h0 => hpg ?_
    unfold Dados.peso; rw [h0]; ring
  by_contra hnc
  obtain ⟨p, hp, hpr, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hpz : zz O.ζ O.x < p := hr.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpr, hr.1⟩)
  have hpt : (p : ℤ) ∣ O.tdet f g P P' := by
    unfold Dados.tdet
    apply dvd_sub
    · exact Dvd.dvd.mul_left (by exact_mod_cast Dvd.dvd.mul_left hpn P.1) _
    · exact Dvd.dvd.mul_left (by exact_mod_cast Dvd.dvd.mul_right hpr P'.2) _
  have ht := eq_de_tdet_zero (t_zero_de_primo H HS hh hpz hpt)
  have h1 : aProd f ∣ aProd g * (P.1 * P.2) := ⟨P'.1 * P'.2, ht⟩
  have h2 : aProd f ∣ P.1 * P.2 := hfg.dvd_of_dvd_mul_left h1
  have h3 : aProd f ∣ P.2 := (coprimo_aspero HS hf hm).dvd_of_dvd_mul_left h2
  have h4 := hfn.eq_one_of_dvd h3
  have := aProd_ge_dois HS hf
  omega

/-! ## 3. A condição sobre os primos auxiliares -/

theorem cop_prodTup_iff {dt : O.J → Fin O.nA → ℕ} (hdt : dt ∈ O.Tup O.nA) (y : ℕ) :
    Nat.Coprime (prodTup dt) y ↔ ∀ i j, ¬ dt i j ∣ y := by
  unfold prodTup
  rw [Nat.coprime_prod_left_iff]
  simp only [Finset.mem_univ, true_implies, Nat.coprime_prod_left_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  exact Nat.Prime.coprime_iff_not_dvd (prime_of_mem_Pint ((mem_Tup.mp hdt i).1 j))

theorem cond_dt_iff (H : O.HipCaixa) (HS : O.HipSup) {dt : O.J → Fin O.nA → ℕ}
    (hdt : dt ∈ O.Tup O.nA) {g f : O.J → ℕ} (hg : g ∈ Afam O.α O.x O.J)
    (hf : f ∈ Afam O.α O.x O.J) {P P' : ℕ × ℕ} (hfg : Nat.Coprime (aProd f) (aProd g))
    (hprim : Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2)
    (hpp : O.pp f g P P' ≠ 0) (hh : O.hmin f g P P' ≠ 0) :
    (O.disp (dt, g, f, P, P') ∧ Nat.Coprime (O.vA (dt, g, f, P, P')).1 (O.vA (dt, g, f, P, P')).2 ∧
        Nat.Coprime (O.vB (dt, g, f, P, P')).1 (O.vB (dt, g, f, P, P')).2)
      ↔ ∀ i j, ¬ dt i j ∣ aProd f * aProd g * P.2 * P'.2 := by
  have hms := cop_m_s H HS hf hg hfg hprim.1 hpp hh
  have hrn := cop_r_n H HS hf hg hfg hprim.2 hpp hh
  have hdg : ∀ i j, dt i j ∣ aProd g ↔ dt i j = g i := fun i j =>
    ⟨fun h => igual_de_dvd_aProd HS hg ((mem_Tup.mp hdt i).1 j) h,
      fun h => h ▸ Finset.dvd_prod_of_mem g (Finset.mem_univ i)⟩
  have hdf : ∀ i j, dt i j ∣ aProd f ↔ dt i j = f i := fun i j =>
    ⟨fun h => igual_de_dvd_aProd HS hf ((mem_Tup.mp hdt i).1 j) h,
      fun h => h ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i)⟩
  unfold disp vA vB
  simp only
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left,
    Nat.coprime_mul_iff_left, cop_prodTup_iff hdt, cop_prodTup_iff hdt]
  constructor
  · rintro ⟨hd, ⟨⟨-, hds⟩, -⟩, ⟨⟨-, hdn⟩, -⟩⟩ i j hdiv
    have hp := prime_of_mem_Pint ((mem_Tup.mp hdt i).1 j)
    rcases (Nat.Prime.dvd_mul hp).mp hdiv with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
      · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
        · exact (hd i).2.1 j ((hdf i j).mp h3)
        · exact (hd i).1 j ((hdg i j).mp h3)
      · exact hdn i j h2
    · exact hds i j h1
  · intro hN
    have hnd : ∀ i j, ¬ dt i j ∣ aProd f ∧ ¬ dt i j ∣ aProd g ∧ ¬ dt i j ∣ P.2 ∧ ¬ dt i j ∣ P'.2 := by
      intro i j
      refine ⟨fun h => hN i j ?_, fun h => hN i j ?_, fun h => hN i j ?_, fun h => hN i j ?_⟩
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _
      · exact Dvd.dvd.mul_left h _
    refine ⟨fun i => ⟨fun j h => (hnd i j).2.1 ((hdg i j).mpr h),
      fun j h => (hnd i j).1 ((hdf i j).mpr h), dif_de_coprimo hf hfg i⟩,
      ⟨⟨hprim.1, fun i j => (hnd i j).2.2.2⟩, hms⟩, ⟨⟨hprim.2, fun i j => (hnd i j).2.2.1⟩, hrn⟩⟩

/-- `∏_i ∏_l w_i(dt i l) = 1/(V^{nA}·prodTup dt)`. -/
theorem prod_wP (dt : O.J → Fin O.nA → ℕ) :
    ∏ i : O.J, ∏ l, O.wP i (dt i l) = 1 / (O.V ^ O.nA * (prodTup dt : ℝ)) := by
  unfold wP V prodTup
  simp only [one_div]
  rw [← Finset.prod_pow, Nat.cast_prod, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_prod, Finset.prod_inv_distrib, mul_inv, ← Finset.prod_inv_distrib]
  rw [← Finset.prod_inv_distrib]
  have : ∏ l : Fin O.nA, ((O.Vi i))⁻¹ = (O.Vi i ^ O.nA)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [← this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [mul_inv, mul_comm]

theorem filtro_Tup (Nn : ℕ) :
    (O.Tup O.nA).filter (fun dt => ∀ i j, ¬ dt i j ∣ Nn)
      = Fintype.piFinset (fun i : O.J => tupInj (O.Pfora i Nn) O.nA) := by
  ext dt
  rw [Finset.mem_filter, mem_Tup, Fintype.mem_piFinset]
  simp only [mem_tupInj, Pfora, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact ⟨fun l => ⟨(h1 i).1 l, h2 i l⟩, (h1 i).2⟩
  · intro h
    exact ⟨fun i => ⟨fun l => (h i).1 l |>.1, (h i).2⟩, fun i l => (h i).1 l |>.2⟩

theorem soma_filtro_wP (Nn : ℕ) :
    ∑ dt ∈ (O.Tup O.nA).filter (fun dt => ∀ i j, ¬ dt i j ∣ Nn),
        ∏ i : O.J, ∏ l, O.wP i (dt i l) = O.Maux Nn := by
  rw [filtro_Tup, soma_pi_massa]
  rfl

/-! ## 4. A soma nos primos auxiliares -/

/-- **A soma em `dt` de uma configuração.** -/
theorem soma_dt_termoD (H : O.HipCaixa) (HS : O.HipSup) {g f : O.J → ℕ}
    (hg : g ∈ Afam O.α O.x O.J) (hf : f ∈ Afam O.α O.x O.J) (P P' : ℕ × ℕ) :
    ∑ dt ∈ O.Tup O.nA, O.termoD (dt, g, f, P, P')
      = if Nat.Coprime (aProd f) (aProd g) then
          (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then
            O.pp f g P P' * O.hmin f g P P' * (O.Maux (aProd f * aProd g * P.2 * P'.2) : ℂ)
          else 0)
        else 0 := by
  by_cases hz : O.pp f g P P' * O.hmin f g P P' = 0
  · have h0 : ∀ dt, O.termoD (dt, g, f, P, P') = 0 := by
      intro dt; unfold termoD; simp only
      split_ifs
      · rw [mul_assoc, hz, mul_zero]
      · rfl
    rw [Finset.sum_eq_zero fun dt _ => h0 dt, hz]
    split_ifs <;> simp
  have hpp : O.pp f g P P' ≠ 0 := fun h => hz (by rw [h, zero_mul])
  have hh : O.hmin f g P P' ≠ 0 := fun h => hz (by rw [h, mul_zero])
  by_cases hfg : Nat.Coprime (aProd f) (aProd g)
  · rw [if_pos hfg]
    by_cases hprim : Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2
    · rw [if_pos hprim]
      set Nn := aProd f * aProd g * P.2 * P'.2
      have e : ∀ dt ∈ O.Tup O.nA, O.termoD (dt, g, f, P, P')
          = if (∀ i j, ¬ dt i j ∣ Nn) then
              ((∏ i : O.J, ∏ l, O.wP i (dt i l) : ℝ) : ℂ) * (O.pp f g P P' * O.hmin f g P P')
            else 0 := by
        intro dt hdt
        unfold termoD
        have hiff := cond_dt_iff H HS hdt hg hf hfg hprim hpp hh
        by_cases hc : ∀ i j, ¬ dt i j ∣ Nn
        · rw [if_pos (hiff.mpr hc), if_pos hc, prod_wP]
          simp only
          ring
        · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
      rw [Finset.sum_congr rfl e, ← Finset.sum_filter, ← Finset.sum_mul, ← Complex.ofReal_sum,
        soma_filtro_wP]
      ring
    · rw [if_neg hprim]
      refine Finset.sum_eq_zero fun dt _ => ?_
      unfold termoD
      rw [if_neg]
      rintro ⟨-, hA, hB⟩
      apply hprim
      unfold vA at hA; unfold vB at hB
      simp only at hA hB
      rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left] at hA hB
      exact ⟨hA.1.1, hB.1.1⟩
  · rw [if_neg hfg]
    refine Finset.sum_eq_zero fun dt _ => ?_
    unfold termoD
    rw [if_neg]
    rintro ⟨hd, -, -⟩
    obtain ⟨i, hi⟩ := ex_igual_de_nao_coprimo HS hf hg hfg
    exact (hd i).2.2 hi

/-- **A soma das configurações é `SminAux`.** -/
theorem somaConf_eq_SminAux (H : O.HipCaixa) (HS : O.HipSup) :
    ∑ c ∈ O.confs, O.termoD c = O.SminAux := by
  have e1 : ∑ c ∈ O.confs, O.termoD c
      = ∑ g ∈ Afam O.α O.x O.J, ∑ f ∈ Afam O.α O.x O.J, ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa,
          ∑ dt ∈ O.Tup O.nA, O.termoD (dt, g, f, P, P') := by
    unfold confs
    rw [Finset.sum_product, Finset.sum_comm, Finset.sum_product]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_product]
  rw [e1]
  unfold SminAux
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun g hg => ?_
  simp_rw [soma_dt_termoD H HS hg hf]
  split_ifs with hfg
  · rfl
  · simp [hfg]

/-- **A identidade (9.12)**, sem `V⁻²` e com tuplas ordenadas. -/
theorem ponte_912 (H : O.HipCaixa) (HS : O.HipSup) {E : ℕ}
    (hE : ∀ dt ∈ O.Tup O.nA, prodTup dt < 2 ^ E) : O.somaDiadica E = O.SminAux := by
  rw [somaDiadica_eq H hE, somaConf_eq_SminAux H HS]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.cop_m_s
#print axioms H1Lichtman.DadosOp.cop_r_n
#print axioms H1Lichtman.DadosOp.soma_dt_termoD
#print axioms H1Lichtman.DadosOp.ponte_912
