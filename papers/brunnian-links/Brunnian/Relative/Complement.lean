module

public import Brunnian.Relative.Exterior
public import Brunnian.Relative.Product
public import Brunnian.Partner.BoundaryOpen
public import Brunnian.Partner.ConnectedCut
public import Brunnian.Partner.Models

/-!
# Models of the positive disk complement and its boundary

Componentwise tubes suffice. Punctured tubes in either
stratum are connected, so deleting the closed cores cannot disconnect
either stratum. In particular no general-position theorem is needed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits SphericalCharts Packing Partner

namespace Puncture

variable {ι : Type} {X C O T : Region}

/-- A closed set having a connected punctured neighborhood can be
deleted without disconnecting the space. -/
theorem remove_one (c : IsConnected X) (cc : IsClosed C) (ho : IsOpen O)
    (co : C ⊆ O) (near : X ∩ O ⊆ T) (sub : T ⊆ X) (p : IsConnected (T \ C)) :
    IsConnected (X \ C) := by
  have be : T \ C ⊆ X \ C := sdiff_subset_sdiff_left sub
  refine ⟨p.nonempty.mono be,isPreconnected_closed_iff.mpr ?_⟩
  intro U W hu hw cover he hg
  have aux {U W : Region} (hu : IsClosed U) (hw : IsClosed W)
      (cover : X \ C ⊆ U ∪ W)
      (he : ((X \ C) ∩ U).Nonempty) (hg : ((X \ C) ∩ W).Nonempty)
      (miss : ¬ ((T \ C) ∩ W).Nonempty) :
      ((X \ C) ∩ (U ∩ W)).Nonempty := by
    have outside {x} (h : x ∈ X \ C) (w : x ∈ W) : x ∈ Oᶜ :=
      fun g => miss ⟨x,⟨near ⟨h.1,g⟩,h.2⟩,w⟩
    have cov : X ⊆ (U ∪ C) ∪ (W ∩ Oᶜ) := by
      intro x hx
      by_cases h : x ∈ C
      · exact Or.inl (Or.inr h)
      · exact (cover ⟨hx,h⟩).imp Or.inl (fun k => ⟨k,outside ⟨hx,h⟩ k⟩)
    have n₁ : (X ∩ (U ∪ C)).Nonempty := he.mono (inter_subset_inter sdiff_subset subset_union_left)
    have n₂ : (X ∩ (W ∩ Oᶜ)).Nonempty :=
      by
        apply hg.mono
        exact fun _ h => ⟨h.1.1,h.2,outside h.1 h.2⟩
    obtain ⟨y,hy,hyu,hyw,hyo⟩ := isPreconnected_closed_iff.mp c.isPreconnected _ _
      (hu.union cc) (hw.inter ho.isClosed_compl) cov n₁ n₂
    have hn : y ∉ C := fun h => hyo (co h)
    exact ⟨y,⟨hy,hn⟩,hyu.resolve_right hn,hyw⟩
  by_cases h : ((T \ C) ∩ W).Nonempty
  · by_cases g : ((T \ C) ∩ U).Nonempty
    · exact (isPreconnected_closed_iff.mp p.isPreconnected U W hu hw (be.trans cover)
        g h).mono (inter_subset_inter be Subset.rfl)
    · rw [inter_comm U W]
      exact aux hw hu (by rw [union_comm]; exact cover) hg he g
  · exact aux hu hw cover he hg h

theorem remove_many [Finite ι] (c : IsConnected X) (L T : ι → Region)
    (cc : ∀ i, IsClosed (L i)) (lt : ∀ i, L i ⊆ T i)
    (sep : Pairwise (fun i j => Disjoint (T i) (T j)))
    (near : ∀ i, ∃ O : Region, IsOpen O ∧ L i ⊆ O ∧ X ∩ O ⊆ T i)
    (p : ∀ i, IsConnected ((X ∩ T i) \ L i)) : IsConnected (X \ ⋃ i, L i) := by
  classical
  suffices ∀ s : Set ι, s.Finite → IsConnected (X \ ⋃ i ∈ s, L i) by
    simpa using this univ (finite_univ)
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa
  | @insert i s hn _ ih =>
    obtain ⟨O,ho,lo,near'⟩ := near i
    rw [biUnion_insert, union_comm, ← sdiff_sdiff]
    refine remove_one (T := X ∩ T i) ih (cc i) ho lo (fun _ hx => ⟨hx.1.1,near' ⟨hx.1.1,hx.2⟩⟩) ?_ (p i)
    intro x hx
    refine ⟨hx.1,?_⟩
    intro h
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp h
    exact disjoint_left.mp (sep (show i ≠ j by rintro rfl; exact hn hj)) hx.2 (lt j hxj)

def punct := {x ∈ disk 2 | 0 < squareSum 0 2 x}

theorem punct_path : IsPathConnected punct := by
  have eq : (fun z : ℝ × V => z.1 • z.2) '' (Ioc 0 1 ×ˢ sphere 1) = punct := by
    ext y
    constructor
    · rintro ⟨⟨t,x⟩,⟨⟨ht,ht'⟩,hx⟩,rfl⟩
      change 0 < t at ht
      change t ≤ 1 at ht'
      have e : squareSum 0 2 (t • x) = t ^ 2 := by rw [squareSum_smul,hx.2,mul_one]
      exact ⟨⟨plane_smul hx.1 _,e.le.trans (by nlinarith)⟩,e.ge.trans_lt' (by positivity)⟩
    · intro hy
      let r := √(squareSum 0 2 y)
      have hr : 0 < r := Real.sqrt_pos.2 hy.2
      have e : r ^ 2 = squareSum 0 2 y := Real.sq_sqrt hy.2.le
      refine ⟨(r,r⁻¹ • y),⟨⟨hr,show r ≤ 1 by nlinarith [hy.1.2]⟩,plane_smul hy.1.1 _,?_⟩,
        smul_inv_smul₀ hr.ne' y⟩
      change squareSum 0 2 (r⁻¹ • y) = 1
      rw [squareSum_smul,← e,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
  rw [← eq]
  exact (((convex_Ioc (𝕜 := ℝ) (0 : ℝ) 1).isPathConnected ⟨1,zero_lt_one,le_rfl⟩).prod
    (path_sphere (n := 1) (by decide) (by decide))).image
    (continuous_fst.smul continuous_snd)

def rim := {x ∈ block | squareSum 2 4 x = 1}

theorem sq_right (z : V) : squareSum 0 2 (right 2 z) = squareSum 2 4 z := by
  rw [squareSum02]
  change z 2 ^ 2 + z 3 ^ 2 = _
  norm_num [squareSum, Fin.sum_univ_succ]

theorem plane_eq (z : V) :
    left 2 z ∈ plane 2 ∧ right 2 z ∈ plane 2 ↔ z ∈ plane 4 :=
  Set.ext_iff.mp (prod_planes 2 2) z

theorem del_core {z : V} (hz : z ∈ block) :
    z ∉ core ↔ 0 < squareSum 0 2 z := by
  rw [squareSum02]
  constructor
  · intro h
    by_contra! e
    exact h ⟨hz,by nlinarith [sq_nonneg (z 1)],by nlinarith [sq_nonneg (z 0)]⟩
  · intro h e
    simp [e.2.1,e.2.2] at h

theorem block_path : IsPathConnected (block \ core) := by
  have eq : Packing.prod 2 punct (disk 2) = block \ core := by
    ext z
    constructor
    · rintro ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃,h₄⟩
      rw [left_sq] at h₁ h₂
      rw [sq_right] at h₄
      have h : z ∈ block := ⟨(plane_eq _).mp ⟨h₀,h₃⟩,h₁,h₄⟩
      exact ⟨h,(del_core h).mpr h₂⟩
    · rintro ⟨h,g⟩
      obtain ⟨a,b⟩ := (plane_eq _).mpr h.1
      exact ⟨⟨⟨a,by rw [left_sq]; exact h.2.1⟩,by rw [left_sq]; exact (del_core h).mp g⟩,
        b,by rw [sq_right]; exact h.2.2⟩
  rw [← eq]
  exact prod_connected (n := 2) (by decide) (fun _ h => h.1.1)
    (fun _ h => h.1) punct_path (path_disk _)

theorem rim_path : IsPathConnected (rim \ core) := by
  have eq : Packing.prod 2 punct (sphere 1) = rim \ core := by
    ext z
    constructor
    · rintro ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃,h₄⟩
      rw [left_sq] at h₁ h₂
      change squareSum 0 2 (right 2 z) = 1 at h₄
      rw [sq_right] at h₄
      have h : z ∈ block := ⟨(plane_eq _).mp ⟨h₀,h₃⟩,h₁,h₄.le⟩
      exact ⟨⟨h,h₄⟩,(del_core h).mpr h₂⟩
    · rintro ⟨⟨h,h'⟩,g⟩
      obtain ⟨a,b⟩ := (plane_eq _).mpr h.1
      exact ⟨⟨⟨a,by rw [left_sq]; exact h.2.1⟩,by rw [left_sq]; exact (del_core h).mp g⟩,
        b,(sq_right z).trans h'⟩
  rw [← eq]
  exact prod_connected (n := 2) (by decide) (fun _ h => h.1.1)
    (fun _ h => h.1) punct_path (path_sphere (by decide) (by decide))

variable {L : ι → Region} {u : ι → V → V}

theorem normal_core : core ⊆ normalOpen := by
  intro x h
  exact ⟨h.1,by simp [squareSum02,h.2.1,h.2.2]⟩

theorem normal_local (h : DiskTubes L u) (i : ι) {x : V} (hx : x ∈ normalOpen) :
    ∃ O : Region, IsOpen O ∧ u i x ∈ O ∧ plus ∩ O ⊆ u i '' normalOpen := by
  have m : ManifoldDim 4 (disk 4) := manifold_disk (by decide) (by decide)
  have b := Fibers.maps_round hx.1
  let U := {z : V | squareSum 0 2 z < 1}
  have ho : IsOpen U := isOpen_lt (continuous_sum 0 2) continuous_const
  obtain ⟨P,hp,hxp,r⟩ := preimage_open_at Fibers.continuous_unround b ho
    (by rw [Fibers.undo hx.1]; exact hx.2)
  have sub : disk 4 ∩ P ⊆ disk 4 \ Fibers.round '' corner := by
    intro y hy
    refine ⟨hy.1,?_⟩
    rintro ⟨z,hz,rfl⟩
    have hz' : squareSum 0 2 (Fibers.unround (Fibers.round z)) < 1 := r hy
    rw [Fibers.undo hz.1,hz.2.1] at hz'
    exact lt_irrefl _ hz'
  obtain ⟨k,hk,lk,rk⟩ := Fibers.off_corner.inverse_exists
  have mk : MapsTo k (disk 4 ∩ P) normalOpen := by
    intro y hy
    have e : Fibers.unround y = k y := by
      conv => lhs; rw [← rk (sub hy)]
      exact Fibers.undo (hk.maps (sub hy)).1
    exact ⟨(hk.maps (sub hy)).1,show k y ∈ U by rw [← e]; exact r hy⟩
  obtain ⟨A,Q,ca,hq,hxq,qa,ap⟩ := compact_near m hp ⟨b,hxp⟩
  have ke := hk.toIsEmb.restrict (ap.trans sub) (Y' := block)
    (fun _ hy => (mk (ap hy)).1)
  have face : MapsTo (u i ∘ k) (edge 4 (disk 4) ∩ Q) (edge 4 plus) := by
    intro y hy
    have g := ap (qa ⟨hy.1.1,hy.2⟩)
    have q : k y ∈ normalOpen := mk g
    have z : Fibers.round (k y) ∈ sphere 3 := by
      rw [rk (sub g)]
      exact standard_disks.edge4.le hy.1
    apply (boundary_plus standard_disks).ge
    apply (h.proper i _ q.1).mpr
    have e : Fibers.fstSq (k y) ≠ 1 := by
      have f := q.2
      rw [squareSum02] at f
      exact f.ne
    have a := ((Fibers.boundary q.1).mp z).resolve_left e
    rw [← sq_right,squareSum02]
    exact a
  obtain ⟨O,o,ho',inc⟩ := compact_open_near m (chart_plus.manifoldDim m) hq ⟨b,hxq⟩ qa
    (ap.trans inter_subset_left) ca ((h.emb i).comp ke) face
  have e : x ∈ block \ corner := ⟨hx.1,fun z => hx.2.ne z.2.1⟩
  rw [comp_apply,lk e] at ho'
  refine ⟨O,o,ho',?_⟩
  exact inc.trans (by rintro _ ⟨y,hy,rfl⟩; exact ⟨_,mk (ap hy),rfl⟩)

theorem rel_open (h : DiskTubes L u) (i : ι) :
    ∃ O : Region, IsOpen O ∧ u i '' normalOpen = plus ∩ O := by
  let W := {O : Region | IsOpen O ∧ plus ∩ O ⊆ u i '' normalOpen}
  refine ⟨⋃₀ W,isOpen_sUnion fun _ h => h.1,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨O,ho,hx',g⟩ := normal_local h i hx
    exact ⟨(h.emb i).maps hx.1,mem_sUnion.mpr ⟨O,⟨ho,g⟩,hx'⟩⟩
  · intro y hy
    obtain ⟨O,ho,hy'⟩ := mem_sUnion.mp hy.2
    exact ho.2 ⟨hy.1,hy'⟩

theorem connected_at (h : DiskTubes L u) (i : ι) {A : Region}
    (ab : A ⊆ block) (eq : ∀ z ∈ block, u i z ∈ X ↔ z ∈ A)
    (c : IsPathConnected (A \ core)) : IsConnected ((X ∩ u i '' block) \ L i) := by
  have e : u i '' (A \ core) = (X ∩ u i '' block) \ L i := by
    rw [← h.center i]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨(eq x (ab hx.1)).mpr hx.1,x,ab hx.1,rfl⟩,?_⟩
      rintro ⟨y,hy,e⟩
      exact hx.2 ((h.emb i).inj hy.1 (ab hx.1) e ▸ hy)
    · rintro ⟨⟨g,x,hx,rfl⟩,d⟩
      exact ⟨x,⟨(eq x hx).mp g,fun q => d ⟨x,q,rfl⟩⟩,rfl⟩
  rw [← e]
  exact c.isConnected.image _ ((h.emb i).smooth.continuousOn.mono (sdiff_subset.trans ab))

theorem connected [Finite ι] (h : DiskTubes L u) (c : IsConnected X) (sub : X ⊆ plus)
    (cc : ∀ i, IsClosed (L i)) (p : ∀ i, IsConnected ((X ∩ u i '' block) \ L i)) :
    IsConnected (X \ ⋃ i, L i) := by
  apply remove_many c L (fun i => u i '' block) cc _ h.disjoint _ p
  · intro i
    rw [← h.center i]
    exact image_mono (fun _ hx => hx.1)
  · intro i
    obtain ⟨O,ho,e⟩ := rel_open h i
    refine ⟨O,ho,?_,?_⟩
    · rw [← h.center i]
      exact (image_mono normal_core).trans (e.le.trans inter_subset_right)
    · exact (inter_subset_inter sub Subset.rfl).trans
        (e.ge.trans (image_mono (fun _ hx => hx.1)))

theorem model {n : ℕ} {B : Body n} (e : B.pts = X) (cc : IsClosed C)
    (g : IsConnected (X \ C)) : ∃ Y : Body n, Y.pts = X \ C := by
  have m : ManifoldDim n X := e ▸ B.manifold
  refine body_of_connected ⟨m.1,m.2.1,fun y hy => ?_⟩ g
  exact (m.2.2 _ hy.1).localize cc.isOpen_compl hy.2
    (by ext z; exact ⟨fun h => ⟨h,h.2⟩,fun h => h.1⟩)

end Puncture

open Puncture

variable {ι : Type} {L : ι → Region} {u : ι → V → V}

theorem DiskTubes.compact_raw (h : DiskTubes L u) : IsCompact (raw u) := by
  choose O ho e using rel_open h
  have r : raw u = plus \ ⋃ i, O i := by
    simp only [raw,e,← inter_iUnion]
    ext x
    exact ⟨fun g => ⟨g.1,fun b => g.2 ⟨g.1,b⟩⟩,fun g => ⟨g.1,fun b => g.2 b.2⟩⟩
  rw [r]
  exact ((compact_sphere 4).of_isClosed_subset closed_plus plus_sub).diff (isOpen_iUnion ho)

/-- Both half-ball and equator disk complements, with their genuine
manifold boundary identification. -/
theorem standard_tubed_models : TubedComplementModels := by
  intro ι inst L h q
  obtain ⟨u,hu,_⟩ := q.neighborhoods h ∅ isClosed_empty (empty_disjoint _)
  have cc : ∀ i, IsClosed (L i) := fun i => (h.compact i).isClosed
  have c := isClosed_iUnion_of_finite cc
  obtain ⟨B,e⟩ := plus_model standard_disks
  obtain ⟨X,hX⟩ := model e c (connected hu (e ▸ B.isConnected) Subset.rfl cc
    (fun i => connected_at hu i Subset.rfl
      (fun _ hz => iff_of_true ((hu.emb i).maps hz) hz) block_path))
  obtain ⟨S,hS,_⟩ := sphere_body (n := 3) (by decide) (by decide)
  have de : IsDiff (Stereo.ball 1) S.pts equator := by
    rw [hS]
    exact chart_plus.toIsEmb.on_image (sphere_disk_subset 3)
      (Stereo.equator (by norm_num : (1 : ℝ)^2 = 1)).symm
  obtain ⟨A,d⟩ := Partner.model_image de
  obtain ⟨E,hE⟩ := model d c (connected hu (d ▸ A.isConnected) equator_sub cc
    (fun i => connected_at hu i (show rim ⊆ block from fun _ hx => hx.1)
      (fun z hz => (hu.proper i z hz).trans (and_iff_right hz).symm) rim_path))
  refine ⟨X,E,hX,hE,?_⟩
  rw [hX,hE,← boundary_plus standard_disks]
  change (plus ∩ (⋃ i, L i)ᶜ) \ inside 4 (plus ∩ (⋃ i, L i)ᶜ) =
    (plus \ inside 4 plus) \ ⋃ i, L i
  rw [inside_inter_open _ _ c.isOpen_compl]
  ext x
  exact ⟨fun h => ⟨⟨h.1.1,fun g => h.2 ⟨g,h.1.2⟩⟩,h.1.2⟩,
    fun h => ⟨⟨h.1.1,h.2⟩,fun g => h.1.2 g.1⟩⟩

/-- The arbitrary-system version under the broad neighborhood theorem. -/
theorem standard_complement_models (P : DiskNeighborhoods) : ComplementModels :=
  fun h => standard_tubed_models h (P.local_tubes h)

end Brunnian.Relative
