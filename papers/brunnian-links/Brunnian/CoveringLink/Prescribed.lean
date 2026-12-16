module

public import Brunnian.CoveringLink.Charts
public import Brunnian.CoveringLink.Pieces
public import Brunnian.Cyclic.Markings
public import Brunnian.Cyclic.LiftedFraming
public import Brunnian.Cyclic.Choices
public import Brunnian.Cyclic.Saturation

/-!
# Cyclic covers in prescribed coordinates

The product over the branching handle is proved on the supplied cover.
We allow an independent choice of chart, normalized source and basings.
For a compact companion we identify the actual connected components
of the full inverse image under the character cover.
-/

@[expose] public section
noncomputable section
namespace Brunnian.CoveringLink.Prescribed
open Function Set CoverGroups KnotUnits

variable {M N I I' : Four} {m d : ℕ} {p q : Fin m → ℕ}
    {D U C U' : LinkData (Fin m)} {K : Tubed M} {J : Tubed N}

theorem same_face {x : M.π} {u v : V → V} (h : Meridian M u x)
    (j k : Emb M N) (hj : EqOn (j.f ∘ u) v seam) (hk : EqOn (k.f ∘ u) v seam) :
    IsConj (j.π x) (k.π x) := by
  obtain ⟨C,a,e,hC,ha,rfl⟩ := h
  have he : EqOn (j.comp a).f (k.comp a).f C.pts := by
    intro z hz
    have hs := hC.le hz
    change j.f (a.f z) = k.f (a.f z)
    rw [ha hs]
    exact (hj hs).trans (hk hs).symm
  obtain ⟨g,hg⟩ := ((j.comp a).induced.congr he).conjugate (k.comp a).induced
  exact isConj_iff.mpr ⟨g,(hg (e zGen)).symm⟩

theorem carry_surgery {X Y Z : Four} {u v r : V → V}
    (s : Surgery X.pts Z.pts u v r) (a : Emb X Y) (ha : IsDiff a.f X.pts Y.pts) :
    ∃ p, Surgery Y.pts Z.pts (a.f ∘ u) v p := by
  obtain ⟨g,hg,hl,_⟩ := ha.inverse_exists
  have k := s.old.post ha
  have hd : IsDiff g (Y.pts \ (a.f ∘ u) '' int4 handle) (X.pts \ u '' int4 handle) := by
    apply hg.sdiff
    · exact (image_mono inside_subset).trans (k.maps ()).image_subset
    · rw [← image_comp]
      exact image_congr fun _ hz => hl (s.old.maps () (inside_subset hz))
  refine ⟨r ∘ g,k,s.new,?_,?_⟩
  · simpa only [drill_single] using s.outside.comp hd
  · intro j z hz
    exact (congrArg r (hl (s.old.maps j (seam_subset_handle hz)))).trans (s.seamEq j z hz)

/-- The product chart, full preimages, and surgery have simultaneous witnesses on an
arbitrary prescribed realization of the ordinary character cover, in a given basing. -/
theorem product_on_given_cover [NeZero d] {i : Fin m} {b : FreeGroup (Fin m) ≃* D.X.π}
    (B : BranchedLink D b i d) (H : Branched.Inputs) (hb : MeridianBasis D.X D.u b)
    (k : Emb D.X D.Y) (hk : ∀ l, EqOn (k.f ∘ D.u l) (D.v l) seam)
    (χ : D.Y.π →* CyclicGroup d)
    (h1 : χ (k.π (b (FreeGroup.of i))) = Multiplicative.ofAdd 1)
    (h0 : ∀ l, l ≠ i → χ (k.π (b (FreeGroup.of l))) = 1)
    (Q : Cover M D.Y) (hQ : Q.π.range = χ.ker) :
    Q.Degree d ∧ ∃ (a : Emb B.F.Y M) (u v r : V → V),
      IsDiff a.f B.F.Y.pts M.pts ∧
      Surgery M.pts B.Λ.Y.pts u v r ∧
      (∃ x : M.π, Q.π x = k.π (b (FreeGroup.of i)) ^ d ∧ Represents M u x) ∧
      (∀ x : M.π, IsConj (k.π (b (FreeGroup.of i)) ^ d) (Q.π x) → Represents M u x) ∧
      (∀ z ∈ handle, Q.f (u z) = D.v i (normalPower d z)) ∧
      (∀ x ∈ M.pts, Q.f x ∈ D.v i '' handle ↔ x ∈ u '' handle) ∧
      (∀ t, ∃ w : V → V, IsDiff w handle handle ∧ EqOn w id (bd4 handle) ∧
        ∀ z ∈ handle, Q.f (a.f (B.F.v (some t) (w z))) = D.v t.2.val z) ∧
      (∀ l : {l // l ≠ i}, ∀ x ∈ M.pts,
        Q.f x ∈ D.v l.val '' handle ↔ ∃ j, x ∈ (a.f ∘ B.F.v (some (j,l))) '' handle) ∧
      (∀ x ∈ drill handle B.F.Y.pts B.F.v, D.p (Q.f (a.f x)) = B.q (B.F.p x)) := by
  have dq := Q.degree_of_character B.model.order h1 hQ
  refine ⟨dq,?_⟩
  obtain ⟨j,P,c,x,u,v,p,bj,hj,hc,hz,dp,hP,hx,hu,op,full,rest,outer⟩ :=
    B.surgery_cover_product H
  have hχ (l : Fin m) : χ (j.π (b (FreeGroup.of l))) = χ (k.π (b (FreeGroup.of l))) := by
    have h := congrArg (Group.Abelianization.lift χ)
      (Branched.meridian_homology (hb l) j k (hj l) (hk l))
    simpa only [Group.Abelianization.lift_apply_of] using h
  have eqc : c = χ := by
    let f := j.π.comp b.toMonoidHom
    have he : c.comp f = χ.comp f := by
      apply FreeGroup.ext_hom
      intro l
      change c (j.π (b (FreeGroup.of l))) = χ (j.π (b (FreeGroup.of l)))
      rw [hχ]
      by_cases e : l = i
      · rw [e,hc,h1]
      · rw [hz l e,h0 l e]
    apply MonoidHom.ext
    intro y
    obtain ⟨z,rfl⟩ := bj.2 y
    obtain ⟨w,rfl⟩ := b.surjective z
    exact DFunLike.congr_fun he w
  subst c
  obtain ⟨a,ha,proj,hπ⟩ := P.same_subgroup Q dp dq (hP.trans hQ.symm)
  have proj' (z : V) (hz : z ∈ B.F.Y.pts) : Q.f (a.f z) = P.f z := proj hz
  obtain ⟨r,hop⟩ := carry_surgery (Z := B.Λ.Y) op a ha
  have pc := (DFunLike.congr_fun hπ x).trans hx
  have hcj := (same_face (hb i) j k (hj i) (hk i)).pow d
  have all (y : M.π) (hy : IsConj (k.π (b (FreeGroup.of i)) ^ d) (Q.π y)) :
      Represents M (a.f ∘ u) y := by
    obtain ⟨w,rfl⟩ := isConj_iff.mp
      (Q.lifted_power_conjugate B.model.order hc hQ pc (hcj.trans hy))
    exact (hu.map a).conj w
  have mem : k.π (b (FreeGroup.of i)) ^ d ∈ Q.π.range := hQ.symm ▸ (powerLift h1).property
  obtain ⟨y,hy⟩ := mem
  obtain ⟨fi,fo⟩ := B.surgery_cover_full P dp H.standard op full rest
  refine ⟨a,a.f ∘ u,v,r,ha,hop,⟨y,hy,all y (by rw [hy])⟩,all,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact (proj' _ (op.old.maps () hz)).trans (full z hz)
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := ha.onto ht
    rw [proj' z hz,fi z hz,image_comp,ha.inj.mem_image_iff (op.old.maps ()).image_subset hz]
  · intro t
    obtain ⟨w,hw,fix,hh⟩ := rest t
    exact ⟨w,hw,fix,fun z hz =>
      (proj' _ (B.F.surgery.old.maps _ (hw.maps hz))).trans (hh z hz)⟩
  · intro l t ht
    obtain ⟨z,hz,rfl⟩ := ha.onto ht
    rw [proj' z hz,fo l z hz]
    apply exists_congr
    intro j
    rw [image_comp,ha.inj.mem_image_iff (B.F.surgery.old.maps _).image_subset hz]
  · intro z hz
    rw [proj' z (drill_subset hz)]
    exact outer z hz

/-- Every actually supplied branch chart on the specified component admits the power model. -/
theorem branched_exists_on_given_chart (P : SpectrumInputs)
    (S : Presented K (axisWord p) U D) (round : M.pts = sphere 4)
    (hm : 2 ≤ m) (hp : ∀ k, 0 < p k) {i : Fin m} {u : V → V}
    (hu : IsEmb u cap (int4 (sphere 4))) (e : u '' belt = D.L i) (hd : 2 ≤ d) :
    ∃ v q, CyclicBranched u v q d := by
  obtain ⟨_,_,R,_,ec,_⟩ := S.adapt P.links.satellite.axis round
  have hm' : 2 ≤ Nat.card (Fin m) := by simpa using hm
  have h := R.branch_disk P.links.recognition P.links.avoidance hm' (.axis hm hp) i
  rw [ec,← e] at h
  exact cyclic_branched_exists P.branch.toModels hu (Bounds.handle P.links.recognition h hu) hd

/-- The full conclusion holds in any specified identification of the cover with S⁴. -/
theorem branch_in_given_coordinates [NeZero d] (P : SpectrumInputs)
    (T : TubularUniqueness cap belt) (S : Presented K (axisWord p) U D)
    (round : M.pts = sphere 4) (hm : 2 ≤ m) (hp : ∀ k, 0 < p k)
    (h : Nonempty (K.ext.π ≃* Zed)) {i : Fin m} {u v q f : V → V}
    (e : u '' belt = D.L i) (a : BranchedSource N u v q d) (hf : IsDiff f N.pts (sphere 4)) :
    ∃ L : LinkData (SheetLabel i d),
      (∀ k : {k // k ≠ i}, f '' (N.pts ∩ q ⁻¹' D.L k.val) = ⋃ j, L.L (j,k)) ∧
      CoveringLinkConclusion K p i d L := by
  obtain ⟨_,C,R,_,ec,_,_⟩ := S.adapt P.links.satellite.axis round
  obtain ⟨_,D',S',_,ed,_,a'⟩ := R.adapt_branch T P.links.recognition.link P.links.recognition.shapes
    (e.trans (congrFun ec i).symm) a
  obtain ⟨g,hg,hgf,hfg⟩ := hf.inverse_exists
  have z := a'.normalize_with P.branch.shapes hf hg hgf hfg
  obtain ⟨_,B,_,_,he,_,c⟩ := proposition_4_1 P.links P.branch S' hm hp h z
  refine ⟨B.Λ,fun k => ?_,c⟩
  rw [← ec,← ed]
  have eq : EqOn (B.q ∘ f) q N.pts := by
    rw [he]
    exact fun _ hx => congrArg q (hgf hx)
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
    apply (B.sphere_preimage k (hf.maps hz)).mp
    rw [show B.q (f z) = q z from eq hz]
    exact hz'
  · rintro ⟨j,hj⟩
    have hx := B.Λ.subset _ hj
    obtain ⟨z,hz,rfl⟩ := hf.onto hx
    refine ⟨z,⟨hz,?_⟩,rfl⟩
    rw [mem_preimage,← eq hz]
    exact (B.sphere_preimage k hx).mpr ⟨j,hj⟩

/-- This strengthens the one-lift argument for the upper bound to actual topological
components of the whole inverse image of a compact piece, for every normalized χ. -/
theorem whole_inverse_image {A : Four} (hc : A.Compact)
    (a : Emb A M) (e : Zed ≃* A.π) {b : FreeGroup (Fin m) ≃* M.π}
    (he : a.π (e zGen) = b (axisWord p)) (hm : 2 ≤ m)
    (χ : M.π →* CyclicGroup d) (y : M.π) (hy : χ y = Multiplicative.ofAdd 1)
    (hd : 2 ≤ d) (Q : Cover N M) (hQ : Q.π.range = χ.ker) :
    ∃ l : ZMod d → Emb A N,
      Branched.Lifts d Q.f A.pts N.pts a.f (fun j => (l j).f) ∧
      (∀ j, Q.π ((l j).π (e zGen)) = y ^ j.val * b (axisWord p) * (y ^ j.val)⁻¹) ∧
      (∀ x ∈ N.pts ∩ Q.f ⁻¹' (a.f '' A.pts), IsDiff Q.f
        (connectedComponentIn (N.pts ∩ Q.f ⁻¹' (a.f '' A.pts)) x) (a.f '' A.pts)) := by
  let : NeZero d := ⟨by omega⟩
  have ht (x : A.π) : χ (a.π x) = 1 := by
    have hw : χ (b (axisWord p)) = 1 := axisWord_map_comm hm (χ.comp b.toMonoidHom)
    obtain ⟨n,rfl⟩ := cyclic_generated e x
    rw [map_zpow,he,map_zpow,hw,one_zpow]
  obtain ⟨l,hl,hπ⟩ := Branched.based_family Branched.whiskerLift Q
    (Q.degree_of_character hd hy hQ) hQ hy a ht
  refine ⟨l,hl,fun j => by rw [hπ,he],?_⟩
  let L := fun j => (l j).f '' A.pts
  have pieces : Pieces L :=
    ⟨fun j => IsCompact.image_of_continuousOn hc (l j).emb.smooth.continuousOn, hl.disjoint⟩
  have eq : N.pts ∩ Q.f ⁻¹' (a.f '' A.pts) = ⋃ j, L j := by
    ext x
    rw [mem_iUnion]
    constructor
    · exact fun h => (hl.full x h.1).mp h.2
    · rintro ⟨j,hj⟩
      have hx := (l j).emb.maps.image_subset hj
      exact ⟨hx,(hl.full x hx).mpr ⟨j,hj⟩⟩
  rw [eq]
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  have ex : connectedComponentIn (⋃ j, L j) x = L j := by
    apply Subset.antisymm
    · exact pieces.contained isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
        ⟨x,mem_connectedComponentIn hx,hj⟩
    · have cx : IsConnected (L j) := A.isConnected.image _ (l j).emb.smooth.continuousOn
      exact cx.isPreconnected.subset_connectedComponentIn hj (subset_iUnion L j)
  rw [ex]
  obtain ⟨g,hg,hlg,_⟩ := (l j).emb.onto_image.inverse_exists
  apply (a.emb.onto_image.comp hg).congr
  rintro _ ⟨z,hz,rfl⟩
  exact (hl.project j hz).trans (congrArg a.f (hlg hz).symm)

end Brunnian.CoveringLink.Prescribed
