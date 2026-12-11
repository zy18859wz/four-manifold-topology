import SurfaceConcordance.GraphBuildSupport

/-! Separation of all the band sets in the product circle at once,
with the transported neighbourhoods in a fixed short arc. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Topology Set Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {N : Type*} [TopologicalSpace N]
def short : Set Ang := angle '' Ioo (-1/4:ℝ) (1/4)

def plateau (e : OpenPartialHomeomorph N Model) (n : ℕ) : Set N :=
  e.source ∩ e ⁻¹' (univ ×ˢ flat (center n) ×ˢ Ioo (-1:ℝ) 1)

theorem plateau_open (e : OpenPartialHomeomorph N Model) (n : ℕ) :
    IsOpen (plateau e n) :=
  e.isOpen_inter_preimage (isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo))

theorem plateau_value (e : OpenPartialHomeomorph N Model) (n : ℕ)
    {p : N} (hp : p ∈ plateau e n) : extend e p = height n :=
  extend_plateau e hp.1 n hp.2.2.1 (Ioo_subset_Icc_self hp.2.2.2)

def placed (f : C(N,ℝ)) (n : ℕ) (B : Set N) : Set (N × Ang) :=
  shift f 1 '' (B ×ˢ {angle (height n)})

theorem exact_intersection (f : C(N,ℝ)) (T B : Set N) (n : ℕ)
    (h : ∀ p ∈ B ∩ T, f p = height n) :
    placed f n B ∩ (T ×ˢ {(0:Ang)}) = (B ∩ T) ×ˢ {(0:Ang)} := by
  ext z
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,ht⟩
    exact ⟨⟨hp.1,ht.1⟩,ht.2⟩
  · rintro ⟨⟨u,v⟩,e⟩
    refine ⟨⟨(z.1,angle (height n)),⟨u,rfl⟩,?_⟩,v,e⟩
    rw [← h z.1 ⟨u,v⟩,shift_graph]
    exact Prod.ext rfl (show z.2 = 0 from e).symm

theorem in_short (f : C(N,ℝ)) (hf : ∀ p, f p ∈ Icc 0 (height 0))
    (n : ℕ) {z : N × Ang} (hz : z.2 ∈ interval n) :
    (shift f 1 z).2 ∈ short := by
  obtain ⟨y,h,e⟩ := hz
  refine ⟨y-f z.1,⟨by linarith [(height_interval h).1,(hf z.1).2,height_bound 0],
    by linarith [(height_interval h).2,(hf z.1).1]⟩,?_⟩
  change angle (y-f z.1) = z.2 - angle (1*f z.1)
  rw [one_mul,← e]
  exact AddCircle.coe_sub _ _ _

def productPatch (f : C(N,ℝ)) (T Z : Set N) (A : ℕ → Set N) (n : ℕ) : Set (N × Ang) :=
  shift f 1 '' ((Zᶜ ∩ (Tᶜ ∪ A n)) ×ˢ interval n)

theorem patch_open (f : C(N,ℝ)) {T Z : Set N} (ht : IsClosed T) (hz : IsClosed Z)
    {A : ℕ → Set N} (ha : ∀ n, IsOpen (A n)) (n : ℕ) :
    IsOpen (productPatch f T Z A n) :=
  (shift f 1).isOpenMap _ ((hz.isOpen_compl.inter
    (ht.isOpen_compl.union (ha n))).prod (interval_open _))

theorem patch_disjoint (f : C(N,ℝ)) (T Z : Set N) (A : ℕ → Set N) :
    Pairwise (fun i j => Disjoint (productPatch f T Z A i) (productPatch f T Z A j)) := by
  intro i j h
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,eq⟩
  obtain rfl := (shift f 1).injective eq
  exact Set.disjoint_left.mp (interval_disjoint h) hp.2 hq.2

theorem separate [ChartedSpace (Euc 3) N] [T2Space N]
    (e : OpenPartialHomeomorph N Model) (hb : box ⊆ e.target)
    (hs : ∀ p ∈ e.source, ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ × ℝ) ∞ (fun q => (e q).2) p)
    (T Z : Set N) (ht : IsClosed T) (hz : IsClosed Z) (avoid : Disjoint Z (e.symm '' box))
    (B : ℕ → Set N) (away : ∀ n, Disjoint (B n) Z)
    (rim : ∀ n, B n ∩ T ⊆ plateau e n) :
    ∃ f : C(N,ℝ), ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f ∧
      (∀ p, f p ∈ Icc 0 (height 0)) ∧
      (∀ p ∈ Z, ∀ s u, shift f s (p,u) = (p,u)) ∧
      (∀ n p, p ∈ plateau e n → f p = height n) ∧
      (∀ n, placed f n (B n) ∩ (T ×ˢ {(0:Ang)}) = (B n ∩ T) ×ˢ {(0:Ang)}) ∧
      ∃ U : ℕ → Set (N × Ang), Pairwise (fun i j => Disjoint (U i) (U j)) ∧
        ∀ n, IsOpen (U n) ∧ placed f n (B n) ⊆ U n ∧ U n ⊆ Zᶜ ×ˢ short ∧
          ∀ z ∈ U n, z.1 ∈ T → z.1 ∈ plateau e n := by
  have sm := extend_smooth e hb hs
  let f : C(N,ℝ) := ⟨extend e,sm.continuous⟩
  refine ⟨f,sm,extend_bounds e,fun p hp => shift_fixed f p
      (extend_zero e (Set.disjoint_left.mp avoid hp)),
    fun n p hp => plateau_value e n hp,
    fun n => exact_intersection f T (B n) n (fun p hp => plateau_value e n (rim n hp)),
    productPatch f T Z (plateau e),patch_disjoint _ _ _ _,?_⟩
  intro n
  refine ⟨patch_open f ht hz (plateau_open e) n,?_,?_,?_⟩
  · apply image_mono
    rintro z ⟨hz₁,hz₂⟩
    have key : z.1 ∈ Tᶜ ∪ plateau e n := by
      by_cases k : z.1 ∈ T
      · exact .inr (rim _ ⟨hz₁,k⟩)
      · exact .inl k
    refine ⟨⟨Set.disjoint_left.mp (away n) hz₁,key⟩,height n,
      (inside _ (height_pos n)).2 (inside _ (height_pos n)).1,?_⟩
    exact (show z.2 = angle (height n) from hz₂).symm
  · rintro _ ⟨z,hz',rfl⟩
    exact ⟨hz'.1.1,in_short f (extend_bounds e) n hz'.2⟩
  · rintro _ ⟨z,hz',rfl⟩ hx
    exact hz'.1.2.resolve_left (fun h => h hx)

def shiftedLoop (f : C(N,ℝ)) (v : N × Ang) (hv : f v.1 = 0) (γ : Path v v) : Path v v where
  toFun t := shift f 1 (γ t)
  continuous_toFun := (shift f 1).continuous.comp γ.continuous
  source' := by rw [γ.source]; exact shift_fixed f _ hv _ _
  target' := by rw [γ.target]; exact shift_fixed f _ hv _ _

theorem shift_loop (f : C(N,ℝ)) (v : N × Ang) (hv : f v.1 = 0) (γ : Path v v) :
    γ.Homotopic (shiftedLoop f v hv γ) := by
  refine ⟨⟨⟨⟨fun z => shift f (z.1:ℝ) (γ z.2),?_⟩,?_,?_⟩,?_⟩⟩
  · exact (shift_continuous f).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (γ.continuous.comp continuous_snd))
  · intro t
    exact shift_initial _ _
  · intro t
    rfl
  · intro s t ht
    change shift f (s:ℝ) (γ t) = γ t
    rcases ht with e|e
    · rw [show t = 0 from e,γ.source]
      exact shift_fixed f _ hv _ _
    · rw [show t = 1 from e,γ.target]
      exact shift_fixed f _ hv _ _

end SurfaceConcordance.GraphBuild
