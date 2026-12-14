/-
# A bijeção passeios ↔ histórias com memória   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13–14/12/2026: "continue até terminar". Item (c) da etapa 1.3 (Lichtman §11): o traço T_R da
  Prop. 9.6 é a soma, sobre as bases v₀, dos momentos com memória e nascimentos verdadeiros.

DEFINIÇÕES
  PhiH = o termo do momento numa história (F, G);  PsiP = o termo de um passeio com posições;
  passeioDe = o passeio de uma história de peso não nulo;  passeioW = o passeio abstrato de um passeio.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `phi_eq` : Φ(F, G) = V^{−(nA+1)}·Ψ(passeio de (F, G)) quando Φ ≠ 0.
  * `Sh_canon` : numa história de peso não nulo a escolha de guardar é a canônica (guardar ⟺ volta).
  * `phi_inj` : o passeio determina a história de peso não nulo.
  * `phi_surj` : a história canônica de um passeio de peso não nulo tem peso não nulo (B ≥ N·|J|).
  * `momento_verd_eq` : momento(bwVerd, N, v₀) = V^{−(nA+1)}·Σ_{f, g} Ψ(f, g).
  * `traco_momento` : V^{−(nA+1)}·T_R = Σ_{v₀} Re momento(bwVerd, 2R, v₀), com B ≥ 2R·|J|.

HIPÓTESES (não provadas aqui)
  * `HipSup`, V_i > 0, e B ≥ N·|J| (o tamanho máximo da memória).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (3.1); B é um parâmetro nosso (cada passo guarda no máximo |J| primos).
-/
import H13Genuino
import H13Passeio
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

section defs
variable (O : DadosOp)

/-- O termo do momento com nascimentos verdadeiros numa história `(F, G)`. -/
noncomputable def PhiH (Dd : ℝ) (B N : ℕ) (v₀ : ℕ × ℕ) (F : Fin (N + 1) → O.SM Dd B)
    (G : Fin N → O.Escolha) : ℂ :=
  pesoH (fun s => ((O.ini bwVerd v₀ s.1 : ℝ) : ℂ)) (fun _ s c s' => O.transM bwVerd Dd s.1 c s'.1)
      (fun s => ((O.fim v₀ s.1 : ℝ) : ℂ)) F G *
    (if distintos (valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) F G) then 1 else 0)

/-- O termo de um passeio com as posições. -/
noncomputable def PsiP (Dd : ℝ) (N : ℕ) (v₀ : ℕ × ℕ) (f : Fin (N + 1) → O.estados Dd)
    (g : Fin N → (O.J → Fin (O.nA + 1))) : ℂ :=
  (if O.piV Dd (f 0) = v₀ then (1 : ℂ) else 0) *
    (∏ e : Fin N, O.Kw Dd (f e.castSucc) (g e) (f e.succ)) *
    (if O.piV Dd (f (Fin.last N)) = v₀ then (1 : ℂ) else 0)

end defs

theorem momento_eq_Phi (Dd : ℝ) (B N : ℕ) (v₀ : ℕ × ℕ) :
    O.momento bwVerd Dd B N v₀ =
      ∑ F : Fin (N + 1) → O.SM Dd B, ∑ G : Fin N → O.Escolha, O.PhiH Dd B N v₀ F G := rfl

theorem phi_partes {Dd : ℝ} {B N : ℕ} {v₀ : ℕ × ℕ} {F : Fin (N + 1) → O.SM Dd B}
    {G : Fin N → O.Escolha} (h : O.PhiH Dd B N v₀ F G ≠ 0) :
    distintos (valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) F G) ∧
    O.ini bwVerd v₀ (F 0).1 ≠ 0 ∧
    (∀ e : Fin N, O.transM bwVerd Dd (F e.castSucc).1 (G e) (F e.succ).1 ≠ 0) ∧
    O.fim v₀ (F (Fin.last N)).1 ≠ 0 := by
  unfold PhiH pesoH at h
  by_cases hd : distintos (valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) F G)
  · rw [if_pos hd, mul_one] at h
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    have h3 := left_ne_zero_of_mul h1
    have h4 := right_ne_zero_of_mul h1
    refine ⟨hd, fun h0 => h3 ?_, fun e he => h4 ?_, fun h0 => h2 ?_⟩
    · show ((O.ini bwVerd v₀ (F 0).1 : ℝ) : ℂ) = 0
      rw [h0]; simp
    · exact Finset.prod_eq_zero (Finset.mem_univ e) he
    · show ((O.fim v₀ (F (Fin.last N)).1 : ℝ) : ℂ) = 0
      rw [h0]; simp
  · rw [if_neg hd, mul_zero] at h; exact absurd rfl h

theorem genuino_phi (HS : O.HipSup) {Dd : ℝ} {B N : ℕ} {v₀ : ℕ × ℕ} {F : Fin (N + 1) → O.SM Dd B}
    {G : Fin N → O.Escolha} (h : O.PhiH Dd B N v₀ F G ≠ 0) (e : Fin (N + 1)) :
    prodTup (F e).1.2.1 ∣ (F e).1.1.1 := by
  obtain ⟨_, hini, hT, _⟩ := phi_partes h
  have := (genuino F G hini hT e.1 (by omega)).1
  exact prodTup_dvd HS (mem_SM (F e)).1 this

/-- O passeio de uma história de peso não nulo. -/
noncomputable def passeioDe (HS : O.HipSup) {Dd : ℝ} {B N : ℕ} {v₀ : ℕ × ℕ}
    (F : Fin (N + 1) → O.SM Dd B) (G : Fin N → O.Escolha) (h : O.PhiH Dd B N v₀ F G ≠ 0) :
    Fin (N + 1) → O.estados Dd :=
  fun e => estDe (F e) (genuino_phi HS h e)

theorem ini_kappa (hV : ∀ i ∈ O.J, 0 < O.Vi i) {v₀ : ℕ × ℕ} {σ : O.EstM} (hv : σ.1 = v₀)
    (hP : σ.2.2 = ∅) (hdv : ∀ i j, σ.2.1 i j ∣ v₀.1) :
    O.ini bwVerd v₀ σ = (O.V ^ (O.nA + 1))⁻¹ := by
  classical
  unfold ini
  rw [if_pos ⟨hv, hP⟩]
  have hb : ∀ i : O.J, ∀ j : Fin (O.nA + 1), bwVerd (σ.2.1 i j) v₀ / O.Vi i = 1 / O.Vi i := by
    intro i j; unfold bwVerd; rw [if_pos (hdv i j)]
  simp_rw [hb]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_pow, ← um_div_V hV, one_div, inv_pow]

/-- **O peso de uma história de peso não nulo é κ vezes o peso do seu passeio.** -/
theorem phi_eq (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} {B N : ℕ} {v₀ : ℕ × ℕ}
    {F : Fin (N + 1) → O.SM Dd B} {G : Fin N → O.Escolha} (h : O.PhiH Dd B N v₀ F G ≠ 0) :
    O.PhiH Dd B N v₀ F G = (((O.V ^ (O.nA + 1))⁻¹ : ℝ) : ℂ) *
      O.PsiP Dd N v₀ (O.passeioDe HS F G h) (fun e => (G e).1) := by
  classical
  obtain ⟨hd, hini, hT, hfim⟩ := phi_partes h
  obtain ⟨hv0, hP0, hdv0⟩ := ini_ne hini
  obtain ⟨hvN, hPN⟩ := fim_ne hfim
  have e_ini := ini_kappa hV hv0 hP0 hdv0
  have e_fim : O.fim v₀ (F (Fin.last N)).1 = 1 := by unfold fim; rw [if_pos ⟨hvN, hPN⟩]
  have e_T : ∀ e : Fin N, O.transM bwVerd Dd (F e.castSucc).1 (G e) (F e.succ).1 =
      O.Kw Dd (O.passeioDe HS F G h e.castSucc) (G e).1 (O.passeioDe HS F G h e.succ) := by
    intro e
    obtain ⟨hcT, hf⟩ := transM_ne (hT e)
    have hprod : ∏ i : O.J, fatorChega bwVerd (F e.castSucc).1.2.2
        ((F e.succ).1.2.1 i ((G e).1 i)) (F e.succ).1.1 = 1 :=
      Finset.prod_eq_one (fun i _ => fatorChega_um (hf i))
    have hcT' := hcT
    obtain ⟨hc, hD1, hD2, _, _, hb1, hb2⟩ := hcT'
    unfold transM
    rw [if_pos hcT, hprod]
    unfold Kw termoT passeioDe estDe
    simp only []
    rw [if_pos hb1, if_pos hb2, if_pos ⟨hc, hD1, hD2⟩]
    push_cast
    ring
  have hp0 : O.piV Dd (O.passeioDe HS F G h 0) = v₀ := hv0
  have hpN : O.piV Dd (O.passeioDe HS F G h (Fin.last N)) = v₀ := hvN
  unfold PhiH pesoH PsiP
  rw [if_pos hd, if_pos hp0, if_pos hpN]
  beta_reduce
  rw [e_ini, e_fim, Finset.prod_congr rfl (fun e _ => e_T e)]
  push_cast
  ring

/-! ## 2. Injetividade: o passeio determina a memória e as escolhas -/

theorem Passeio.ext' {W W' : O.Passeio} (hN : W.N = W'.N) (hT : W.T = W'.T) (hL : W.L = W'.L)
    (hV : W.V = W'.V) : W = W' := by
  cases W; cases W'
  simp only at hN hT hL hV
  subst hN hT hL hV
  rfl

section hist
variable {Dd : ℝ} {B N : ℕ} {v₀ : ℕ × ℕ} {F : Fin (N + 1) → O.SM Dd B} {G : Fin N → O.Escolha}

theorem compat_phi (h : O.PhiH Dd B N v₀ F G ≠ 0) :
    ∀ e : Fin N, compat (G e).1 (F e.castSucc).1.2.1 (F e.succ).1.2.1 :=
  fun e => (transM_ne ((phi_partes h).2.2.1 e)).1.1

theorem mem0_phi (h : O.PhiH Dd B N v₀ F G ≠ 0) : (F 0).1.2.2 = ∅ :=
  (ini_ne (phi_partes h).2.1).2.1

theorem memNova_phi (h : O.PhiH Dd B N v₀ F G ≠ 0) :
    ∀ e : Fin N, (F e.succ).1.2.2 = O.memNova (F e.castSucc).1.2.2 (G e)
      (F e.castSucc).1.1 (F e.castSucc).1.2.1 (F e.succ).1.2.1 :=
  fun e => (transM_ne ((phi_partes h).2.2.1 e)).1.2.2.2.2.1

/-- **Numa história de peso não nulo a escolha de guardar é a canônica.** -/
theorem Sh_canon (HS : O.HipSup) (h : O.PhiH Dd B N v₀ F G ≠ 0) :
    Sh G = (O.passeioH F G (compat_phi h)).Scan := by
  have hm := memH F G (compat_phi h) (mem0_phi h) (memNova_phi h)
  have hN : (O.passeioH F G (compat_phi h)).memG (Sh G) (O.passeioH F G (compat_phi h)).N = ∅ := by
    show (O.passeioH F G (compat_phi h)).memG (Sh G) N = ∅
    rw [← hm N le_rfl]
    exact (fim_ne (phi_partes h).2.2.2).2
  have hd : (O.passeioH F G (compat_phi h)).distAbs (Sh G) :=
    distAbs_de_distintos F G (compat_phi h) (mem0_phi h) (memNova_phi h) (phi_partes h).1
  funext k
  by_cases hk : k < N
  · exact (O.passeioH F G (compat_phi h)).S_eq_Scan HS (Sh G) hN hd hk
  · unfold Sh; rw [dif_neg hk]
    symm
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨k', h1, h2, _⟩ := ((O.passeioH F G (compat_phi h)).mem_Scan k i).mp hi
    exact hk (by have : (O.passeioH F G (compat_phi h)).N = N := rfl; omega)

end hist

theorem phi_inj (HS : O.HipSup) {Dd : ℝ} {B N : ℕ} {v₀ : ℕ × ℕ}
    {F F' : Fin (N + 1) → O.SM Dd B} {G G' : Fin N → O.Escolha}
    (h : O.PhiH Dd B N v₀ F G ≠ 0) (h' : O.PhiH Dd B N v₀ F' G' ≠ 0)
    (hw : O.passeioDe HS F G h = O.passeioDe HS F' G' h')
    (hp : (fun e => (G e).1) = (fun e => (G' e).1)) : F = F' ∧ G = G' := by
  have hv : ∀ e, ((F e).1.1, (F e).1.2.1) = ((F' e).1.1, (F' e).1.2.1) := fun e =>
    congrArg Subtype.val (congrFun hw e)
  have hpe : ∀ e, (G e).1 = (G' e).1 := fun e => congrFun hp e
  have hWW : O.passeioH F G (compat_phi h) = O.passeioH F' G' (compat_phi h') := by
    refine Passeio.ext' (W := O.passeioH F G (compat_phi h)) (W' := O.passeioH F' G' (compat_phi h'))
      rfl ?_ ?_ ?_
    · funext k
      simp only [passeioH]
      split_ifs with hk
      · exact congrArg (fun z : (ℕ × ℕ) × (O.J → Fin (O.nA + 1) → ℕ) => z.2) (hv ⟨k, by omega⟩)
      · exact congrArg (fun z : (ℕ × ℕ) × (O.J → Fin (O.nA + 1) → ℕ) => z.2) (hv (Fin.last N))
    · funext k
      simp only [passeioH]
      split_ifs with hk
      · exact hpe ⟨k, hk⟩
      · rfl
    · funext k
      simp only [passeioH]
      split_ifs with hk
      · exact congrArg (fun z : (ℕ × ℕ) × (O.J → Fin (O.nA + 1) → ℕ) => z.1) (hv ⟨k, by omega⟩)
      · exact congrArg (fun z : (ℕ × ℕ) × (O.J → Fin (O.nA + 1) → ℕ) => z.1) (hv (Fin.last N))
  have hS : Sh G = Sh G' := by rw [Sh_canon HS h, Sh_canon HS h', hWW]
  have hm := memH F G (compat_phi h) (mem0_phi h) (memNova_phi h)
  have hm' := memH F' G' (compat_phi h') (mem0_phi h') (memNova_phi h')
  have hP : ∀ k (hk : k ≤ N), (F ⟨k, by omega⟩).1.2.2 = (F' ⟨k, by omega⟩).1.2.2 := by
    intro k hk
    rw [hm k hk, hm' k hk, hWW, hS]
  refine ⟨funext (fun e => Subtype.ext ?_), funext (fun e => Prod.ext (hpe e) ?_)⟩
  · have h1 := hv e
    have h2 := hP e.1 (by omega)
    have e1 : (F e).1.1 = (F' e).1.1 :=
      congrArg (fun z : (ℕ × ℕ) × (O.J → Fin (O.nA + 1) → ℕ) => z.1) h1
    have e2 : (F e).1.2.1 = (F' e).1.2.1 :=
      congrArg (fun z : (ℕ × ℕ) × (O.J → Fin (O.nA + 1) → ℕ) => z.2) h1
    exact Prod.ext e1 (Prod.ext e2 h2)
  · have := congrFun hS e.1
    unfold Sh at this
    rw [dif_pos e.2, dif_pos e.2] at this
    exact this

/-! ## 3. Sobrejetividade: a história canônica de um passeio -/

/-- O passeio abstrato de um passeio com posições. -/
noncomputable def passeioW {Dd : ℝ} {N : ℕ} (f : Fin (N + 1) → O.estados Dd)
    (g : Fin N → (O.J → Fin (O.nA + 1)))
    (hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2) : O.Passeio where
  N := N
  T := fun k => if h : k ≤ N then (f ⟨k, by omega⟩).1.2 else (f (Fin.last N)).1.2
  L := fun k => if h : k < N then g ⟨k, h⟩ else fun _ => 0
  V := fun k => if h : k ≤ N then (f ⟨k, by omega⟩).1.1 else (f (Fin.last N)).1.1
  hT := by
    intro k hk
    simp only [dif_pos hk]
    exact (mem_estados.mp (f _).2).2.1
  hc := by
    intro k hk
    simp only [dif_pos hk, dif_pos hk.le, dif_pos (show k + 1 ≤ N by omega)]
    exact hc ⟨k, hk⟩

theorem memG_memorias (W : O.Passeio) (S : ℕ → Finset O.J) {B : ℕ} (hB : W.N * O.J.card ≤ B)
    {k : ℕ} (hk : k ≤ W.N) : W.memG S k ∈ O.memorias B := by
  unfold memorias
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨k₀, hk₀, i, _, rfl, _⟩ := (W.mem_memG S k q).mp hq
    have hd := W.dep_int (k := k₀) (by omega) i
    have hp : 0 < W.dep k₀ i := (prime_of_mem_Pint hd).pos
    unfold univPR
    rw [Finset.mem_biUnion]
    refine ⟨W.dep k₀ i, Finset.mem_biUnion.mpr ⟨i.1, i.2, hd⟩, ?_⟩
    rw [Finset.mem_image]
    exact ⟨linP (W.dep k₀ i) (W.V k₀), Finset.mem_range.mpr (by have := linP_le hp (W.V k₀); omega),
      rfl⟩
  · have := W.card_memG S k
    have h2 : k * O.J.card ≤ W.N * O.J.card := Nat.mul_le_mul_right _ hk
    omega

theorem mem_estadosM_de {Dd : ℝ} {B : ℕ} (s : O.estados Dd) (P : Finset (ℕ × ℕ))
    (hP : P ∈ O.memorias B) (hcons : O.consist (s.1.1, s.1.2, P)) :
    ((s.1.1, s.1.2, P) : O.EstM) ∈ O.estadosM Dd B := by
  obtain ⟨hce, ht, _⟩ := mem_estados.mp s.2
  unfold estadosM
  simp only [Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨⟨hce.1, hce.2.1⟩, ht, hP⟩, hce.2.2, hcons⟩

theorem Kw_ne {Dd : ℝ} {s s' : O.estados Dd} {l : O.J → Fin (O.nA + 1)} (h : O.Kw Dd s l s' ≠ 0) :
    O.bomL s.1 ∧ O.bomL s'.1 ∧ (compat l s.1.2 s'.1.2 ∧ Dd ≤ (prodTup (dPos s.1.2 l) : ℝ) ∧
      (prodTup (dPos s.1.2 l) : ℝ) < 2 * Dd) := by
  classical
  unfold Kw at h
  by_cases hb : O.bomL s.1
  · by_cases hb' : O.bomL s'.1
    · refine ⟨hb, hb', ?_⟩
      by_contra hn
      apply h
      unfold termoT
      rw [if_neg hn]; simp
    · exfalso; apply h; rw [if_neg hb']; simp
  · exfalso; apply h; rw [if_neg hb]; simp

theorem psi_partes {Dd : ℝ} {N : ℕ} {v₀ : ℕ × ℕ} {f : Fin (N + 1) → O.estados Dd}
    {g : Fin N → (O.J → Fin (O.nA + 1))} (h : O.PsiP Dd N v₀ f g ≠ 0) :
    O.piV Dd (f 0) = v₀ ∧ O.piV Dd (f (Fin.last N)) = v₀ ∧
      ∀ e : Fin N, O.Kw Dd (f e.castSucc) (g e) (f e.succ) ≠ 0 := by
  unfold PsiP at h
  by_cases h1 : O.piV Dd (f 0) = v₀
  · by_cases h2 : O.piV Dd (f (Fin.last N)) = v₀
    · rw [if_pos h1, if_pos h2, one_mul, mul_one] at h
      exact ⟨h1, h2, fun e he => h (Finset.prod_eq_zero (Finset.mem_univ e) he)⟩
    · rw [if_neg h2, mul_zero] at h; exact absurd rfl h
  · rw [if_neg h1, zero_mul, zero_mul] at h; exact absurd rfl h

theorem entrada_dvd {Dd : ℝ} (s : O.estados Dd) (i : O.J) (j : Fin (O.nA + 1)) :
    s.1.2 i j ∣ s.1.1.1 := by
  have hp := (mem_estados.mp s.2).2.2
  have h1 : s.1.2 i j ∣ ∏ l, s.1.2 i l := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have h2 : ∏ l, s.1.2 i l ∣ prodTup s.1.2 :=
    Finset.dvd_prod_of_mem (fun i => ∏ l, s.1.2 i l) (Finset.mem_univ i)
  exact h1.trans (h2.trans hp)

/-- **A história canônica de um passeio de peso não nulo** tem peso não nulo e devolve o passeio. -/
theorem phi_surj (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} {B N : ℕ}
    (hB : N * O.J.card ≤ B) {v₀ : ℕ × ℕ} {f : Fin (N + 1) → O.estados Dd}
    {g : Fin N → (O.J → Fin (O.nA + 1))} (hψ : O.PsiP Dd N v₀ f g ≠ 0) :
    ∃ (F : Fin (N + 1) → O.SM Dd B) (G : Fin N → O.Escolha) (hΦ : O.PhiH Dd B N v₀ F G ≠ 0),
      O.passeioDe HS F G hΦ = f ∧ (fun e => (G e).1) = g := by
  classical
  obtain ⟨hv0, hvN, hK⟩ := psi_partes hψ
  have hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2 :=
    fun e => (Kw_ne (hK e)).2.2.1
  set W := O.passeioW f g hc with hWdef
  have hWN : W.N = N := rfl
  have hWT : ∀ k (hk : k ≤ N), W.T k = (f ⟨k, by omega⟩).1.2 := by
    intro k hk; simp only [hWdef, passeioW, dif_pos hk]
  have hWV : ∀ k (hk : k ≤ N), W.V k = (f ⟨k, by omega⟩).1.1 := by
    intro k hk; simp only [hWdef, passeioW, dif_pos hk]
  have hWL : ∀ k (hk : k < N), W.L k = g ⟨k, hk⟩ := by
    intro k hk; simp only [hWdef, passeioW, dif_pos hk]
  -- consistência e memória
  have hcons : ∀ k (hk : k ≤ N), O.consist ((f ⟨k, by omega⟩).1.1, (f ⟨k, by omega⟩).1.2,
      W.memG W.Scan k) := by
    intro k hk
    refine ⟨fun q hq i j => ?_, fun q hq q' hq' hqq => W.memG_unico HS W.Scan hk hq hq' hqq⟩
    have := W.memG_fora HS W.Scan hk hq i j
    rwa [hWT k hk] at this
  let F : Fin (N + 1) → O.SM Dd B := fun k =>
    ⟨((f k).1.1, (f k).1.2, W.memG W.Scan k), mem_estadosM_de (f k) _
      (memG_memorias W W.Scan (by rw [hWN]; exact hB) (by rw [hWN]; omega)) (hcons k.1 (by omega))⟩
  let G : Fin N → O.Escolha := fun e => (g e, W.Scan e.1)
  have hcF : ∀ e : Fin N, compat (G e).1 (F e.castSucc).1.2.1 (F e.succ).1.2.1 := hc
  have h0 : (F 0).1.2.2 = ∅ := rfl
  have hm : ∀ e : Fin N, (F e.succ).1.2.2 = O.memNova (F e.castSucc).1.2.2 (G e)
      (F e.castSucc).1.1 (F e.castSucc).1.2.1 (F e.succ).1.2.1 := by
    intro e
    show W.memG W.Scan (e.1 + 1) = O.memNova (W.memG W.Scan e.1) (g e, W.Scan e.1)
      (f e.castSucc).1.1 (f e.castSucc).1.2 (f e.succ).1.2
    rw [Passeio.memG_succ, hWL e.1 e.2, hWV e.1 e.2.le, hWT e.1 e.2.le, hWT (e.1 + 1) e.2]
    rfl
  have hWH : O.passeioH F G hcF = W := by
    refine Passeio.ext' (W := O.passeioH F G hcF) (W' := W) rfl ?_ ?_ ?_
    · funext k; rfl
    · funext k; rfl
    · funext k; rfl
  have hSh : Sh G = W.Scan := by
    funext k
    by_cases hk : k < N
    · unfold Sh; rw [dif_pos hk]
    · unfold Sh; rw [dif_neg hk]
      symm
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨k', h1, h2, _⟩ := (W.mem_Scan k i).mp hi
      exact hk (by omega)
  -- a distinção
  have hdist : distintos (valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) F G) := by
    apply distintos_de_distAbs F G hcF h0 hm HS
    rw [hWH, hSh]
    exact W.distAbs_Scan HS
  -- os retas guardadas são os primos
  have hgen : ∀ k (hk : k ≤ N), ∀ i j, W.T k i j ∣ (W.V k).1 := by
    intro k hk i j
    rw [hWT k hk, hWV k hk]
    exact entrada_dvd _ i j
  have hretas : ∀ k (hk : k ≤ N), ∀ q ∈ W.memG W.Scan k, q.2 = q.1 := by
    intro k hk q hq
    obtain ⟨k₀, hk₀, i, _, rfl, _⟩ := (W.mem_memG W.Scan k q).mp hq
    exact linP_self (by exact_mod_cast hgen k₀ (by omega) i (W.L k₀ i))
  -- cada transição
  have hT : ∀ e : Fin N, O.transM bwVerd Dd (F e.castSucc).1 (G e) (F e.succ).1 ≠ 0 := by
    intro e
    obtain ⟨hb1, hb2, hc', hD1, hD2⟩ := Kw_ne (hK e)
    have hdet : (prodTup (dPos (f e.castSucc).1.2 (g e)) : ℤ) ∣ detN (f e.castSucc).1.1 (f e.succ).1.1 := by
      have hx : prodTup (dPos (f e.castSucc).1.2 (g e)) ∣ (f e.castSucc).1.1.1 := by
        have := (mem_estados.mp (f e.castSucc).2).2.2
        rw [prodTup_split _ (g e)] at this
        exact (Dvd.intro_left _ rfl).trans this
      have hx' : prodTup (dPos (f e.castSucc).1.2 (g e)) ∣ (f e.succ).1.1.1 := by
        have := (mem_estados.mp (f e.succ).2).2.2
        rw [prodTup_split _ (g e), hc'.1] at this
        exact (Dvd.intro_left _ rfl).trans this
      unfold detN
      exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hx) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hx') _)
    have hcT : O.condT Dd (F e.castSucc).1 (G e) (F e.succ).1 :=
      ⟨hc', hD1, hD2, hdet, hm e, hb1, hb2⟩
    have hf1 : ∀ i : O.J, fatorChega bwVerd (W.memG W.Scan e.1)
        ((f e.succ).1.2 i (g e i)) (f e.succ).1.1 = 1 := by
      intro i
      have hai : (f e.succ).1.2 i (g e i) ∣ (f e.succ).1.1.1 := entrada_dvd _ i _
      unfold fatorChega
      by_cases hp : ∃ ℓ, ((f e.succ).1.2 i (g e i), ℓ) ∈ W.memG W.Scan e.1
      · rw [if_pos hp, if_pos]
        intro ℓ hℓ
        have := hretas e.1 e.2.le _ hℓ
        simp only at this
        rw [this, linP_self (by exact_mod_cast hai)]
      · rw [if_neg hp]
        unfold bwVerd
        rw [if_pos hai]
    have hval : O.transM bwVerd Dd (F e.castSucc).1 (G e) (F e.succ).1 =
        O.Kw Dd (f e.castSucc) (g e) (f e.succ) := by
      unfold transM
      rw [if_pos hcT]
      have hprod : ∏ i : O.J, fatorChega bwVerd (F e.castSucc).1.2.2
          ((F e.succ).1.2.1 i ((G e).1 i)) (F e.succ).1.1 = 1 :=
        Finset.prod_eq_one (fun i _ => hf1 i)
      rw [hprod]
      unfold Kw termoT
      rw [if_pos hb1, if_pos hb2, if_pos ⟨hc', hD1, hD2⟩]
      push_cast
      ring
    rw [hval]
    exact hK e
  have hini : O.ini bwVerd v₀ (F 0).1 ≠ 0 := by
    have hdv : ∀ i j, (F 0).1.2.1 i j ∣ v₀.1 := by
      intro i j
      have := entrada_dvd (f 0) i j
      rw [show (f 0).1.1 = v₀ from hv0] at this
      exact this
    rw [ini_kappa hV hv0 h0 hdv]
    have hV0 : 0 < O.V := Finset.prod_pos (fun i _ => hV i i.2)
    positivity
  have hfim : O.fim v₀ (F (Fin.last N)).1 ≠ 0 := by
    have hP : (F (Fin.last N)).1.2.2 = ∅ := W.memG_Scan_N
    unfold fim
    rw [if_pos ⟨hvN, hP⟩]
    norm_num
  have hΦ : O.PhiH Dd B N v₀ F G ≠ 0 := by
    unfold PhiH pesoH
    rw [if_pos hdist, mul_one]
    beta_reduce
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact_mod_cast hini
    · exact Finset.prod_ne_zero_iff.mpr (fun e _ => hT e)
    · exact_mod_cast hfim
  exact ⟨F, G, hΦ, funext (fun e => rfl), rfl⟩

/-! ## 4. O momento com nascimentos verdadeiros é κ vezes a soma dos passeios -/

/-- **A bijeção passeios ↔ histórias com memória** (Lichtman §11: guardar ⟺ o primo volta):
o momento com nascimentos verdadeiros é `V^{−(nA+1)}` vezes a soma dos passeios que começam e
terminam em `v₀`. -/
theorem momento_verd_eq (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} {B N : ℕ}
    (hB : N * O.J.card ≤ B) (v₀ : ℕ × ℕ) :
    O.momento bwVerd Dd B N v₀ = (((O.V ^ (O.nA + 1))⁻¹ : ℝ) : ℂ) *
      ∑ f : Fin (N + 1) → O.estados Dd, ∑ g : Fin N → (O.J → Fin (O.nA + 1)),
        O.PsiP Dd N v₀ f g := by
  rw [momento_eq_Phi, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun F G => O.PhiH Dd B N v₀ F G),
    ← Fintype.sum_prod_type'
      (f := fun f g => (((O.V ^ (O.nA + 1))⁻¹ : ℝ) : ℂ) * O.PsiP Dd N v₀ f g)]
  refine Finset.sum_bij_ne_zero (fun x _ hx => (O.passeioDe HS x.1 x.2 hx, fun e => (x.2 e).1))
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x _ hx y _ hy hxy
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    obtain ⟨hF, hG⟩ := phi_inj HS hx hy h1 h2
    exact Prod.ext hF hG
  · intro b _ hb
    have hψ : O.PsiP Dd N v₀ b.1 b.2 ≠ 0 := right_ne_zero_of_mul hb
    obtain ⟨F, G, hΦ, hw, hp⟩ := phi_surj HS hV hB hψ
    exact ⟨(F, G), Finset.mem_univ _, hΦ, Prod.ext hw hp⟩
  · intro x _ hx
    exact phi_eq HS hV hx

/-- **O traço de h96 é a soma dos momentos com nascimentos verdadeiros** (item (c)):
`V^{−(nA+1)}·T_R = Σ_{v₀} Re momento(bwVerd, 2R, v₀)`, com memória até `B ≥ 2R·|J|`. -/
theorem traco_momento (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} {B R : ℕ}
    (hB : 2 * R * O.J.card ≤ B) :
    (O.V ^ (O.nA + 1))⁻¹ * TRsoma (O.piV Dd) (O.Amat O.bomL Dd) R =
      ∑ v ∈ Finset.univ.image (O.piV Dd), (O.momento bwVerd Dd B (2 * R) v).re := by
  rw [TR_hist, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [momento_verd_eq HS hV hB v, Complex.re_ofReal_mul]
  rfl
end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.phi_eq
#print axioms H1Lichtman.DadosOp.phi_inj
#print axioms H1Lichtman.DadosOp.memG_memorias
#print axioms H1Lichtman.DadosOp.phi_surj
#print axioms H1Lichtman.DadosOp.momento_verd_eq
#print axioms H1Lichtman.DadosOp.traco_momento
