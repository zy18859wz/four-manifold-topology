module

public import Brunnian.Relative.LocalTubes
public import Brunnian.Bing.Subdivision
public import Brunnian.Branched.SmallCharts

/-!
# The generation part of van Kampen for two relatively closed pieces

Use a common basepoint in the intersection and whiskers in the appropriate
piece. A sufficiently small path is homotopic to a concatenation of two
paths lying in individual pieces. This follows by joining its endpoints
to the center of a simply connected chart. Subdivision then suffices.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.ClosedSplit
open Set Function CategoryTheory Bing Topology

variable {X : Four} {A B : Set X.pts} {x y : X.pts}

theorem paths_near {N : Set X.pts} (hn : IsOpen N) (hx : x ∈ N)
    (ha : IsClosed A) (ca : LocallyPathConnectedSpace A) :
    ∃ W : Set X.pts, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W ∩ A, ∃ p : Path x y, range p ⊆ N ∩ A := by
  by_cases h : x ∈ A
  · let z : A := ⟨x,h⟩
    have hz : Subtype.val ⁻¹' N ∈ 𝓝 z := (hn.preimage continuous_subtype_val).mem_nhds hx
    obtain ⟨U,⟨hu,zu,cu⟩,un⟩ := (isOpen_isPathConnected_basis z).mem_iff.mp hz
    obtain ⟨W,hw,ew⟩ := isOpen_induced_iff.mp hu
    refine ⟨W,hw,show z ∈ Subtype.val ⁻¹' W by rw [ew]; exact zu,?_⟩
    rintro y ⟨yw,ya⟩
    have yu : (⟨y,ya⟩ : A) ∈ U := ew.le yw
    obtain ⟨p,hp⟩ := cu.joinedIn z zu _ yu
    refine ⟨p.map continuous_subtype_val,?_⟩
    rintro _ ⟨t,rfl⟩
    exact ⟨un (hp t),(p t).property⟩
  · exact ⟨Aᶜ,ha.isOpen_compl,h,fun _ g => (g.1 g.2).elim⟩

def Local (δ : Basings X) (H : Subgroup X.π) (A : Set X.pts) : Prop :=
  ∀ {x y : X.pts} (p : Path x y), range p ⊆ A → basedPath δ p ∈ H

theorem all_local (ha : IsClosed A) (ca : LocallyPathConnectedSpace A)
    (hb : IsClosed B) (cb : LocallyPathConnectedSpace B) (cov : ∀ x, x ∈ A ∨ x ∈ B)
    (δ : Basings X) (H : Subgroup X.π) (a : Local δ H A) (b : Local δ H B) :
    ∀ g : X.π, g ∈ H := by
  obtain ⟨N⟩ := Classifying.neighborhoods X
  have t (x : X.pts) : ∃ W : Set X.pts, IsOpen W ∧ x ∈ W ∧ Local δ H W := by
    obtain ⟨U,hu,xu,ua⟩ := paths_near (N.isOpen x) (N.center x) ha ca
    obtain ⟨V,hv,xv,vb⟩ := paths_near (N.isOpen x) (N.center x) hb cb
    refine ⟨N.patch x ∩ (U ∩ V),(N.isOpen x).inter (hu.inter hv),⟨N.center x,xu,xv⟩,?_⟩
    have d (y : X.pts) (hy : y ∈ N.patch x ∩ (U ∩ V)) :
        ∃ p : Path x y, range p ⊆ N.patch x ∧ basedPath δ p ∈ H ∧ basedPath δ p.symm ∈ H := by
      rcases cov y with ya|yb
      · obtain ⟨p,hp⟩ := ua y ⟨hy.2.1,ya⟩
        exact ⟨p,hp.trans inter_subset_left,a p (hp.trans inter_subset_right),
          a p.symm (by rw [Path.symm_range]; exact hp.trans inter_subset_right)⟩
      · obtain ⟨p,hp⟩ := vb y ⟨hy.2.2,yb⟩
        exact ⟨p,hp.trans inter_subset_left,b p (hp.trans inter_subset_right),
          b p.symm (by rw [Path.symm_range]; exact hp.trans inter_subset_right)⟩
    intro y z p hp
    obtain ⟨q,hq,_,h⟩ := d y (path_source_in hp)
    obtain ⟨r,hr,k,_⟩ := d z (path_target_in hp)
    have w : range (q.symm.trans r) ⊆ N.patch x := by
      rw [Path.trans_range,Path.symm_range]
      exact union_subset hq hr
    rw [basedPath_homotopic δ (homotopic_in (N.simple x) (hp.trans inter_subset_left) w),
      basedPath_mul]
    exact H.mul_mem k h
  choose W ow xw hw using t
  intro g
  obtain ⟨p,rfl⟩ := basedPath_surjective δ g
  exact path_subgroup δ H W ow (fun i => hw i) p (fun x _ => ⟨x,xw x⟩)

theorem path_symm (δ : Basings X) (p : Path x y) : basedPath δ p.symm = (basedPath δ p)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [← basedPath_mul,basedPath_homotopic δ (Path.Homotopic.trans_symm p),basedPath_refl]

theorem generate (ha : IsClosed A) (ca : LocallyPathConnectedSpace A)
    (hb : IsClosed B) (cb : LocallyPathConnectedSpace B) (cov : ∀ x, x ∈ A ∨ x ∈ B)
    (a : IsPathConnected A) (b : IsPathConnected B) (c : IsPathConnected (A ∩ B))
    (z : X.pts) (hz : z ∈ A ∩ B) (δ : Basings X) (H : Subgroup X.π)
    (la : ∀ p : Path z z, range p ⊆ A → basedPath δ p ∈ H)
    (lb : ∀ p : Path z z, range p ⊆ B → basedPath δ p ∈ H) :
    ∀ g : X.π, g ∈ H := by
  have whisker (x : X.pts) :
      ∃ p : Path x z, (x ∈ A → range p ⊆ A) ∧ (x ∈ B → range p ⊆ B) := by
    by_cases h : x ∈ A
    · by_cases k : x ∈ B
      · obtain ⟨p,hp⟩ := c.joinedIn x ⟨h,k⟩ z hz
        exact ⟨p,fun _ => (range_subset_iff.mpr hp).trans inter_subset_left,
          fun _ => (range_subset_iff.mpr hp).trans inter_subset_right⟩
      obtain ⟨p,hp⟩ := a.joinedIn x h z hz.1
      exact ⟨p,fun _ => range_subset_iff.mpr hp,fun k' => (k k').elim⟩
    obtain ⟨p,hp⟩ := b.joinedIn x ((cov x).resolve_left h) z hz.2
    exact ⟨p,fun h' => (h h').elim,fun _ => range_subset_iff.mpr hp⟩
  choose p pa pb using whisker
  let u : X.pts → X.π := fun x => basedPath δ (p x)
  have loc {W : Set X.pts} (pw : ∀ x ∈ W, range (p x) ⊆ W)
      (l : ∀ q : Path z z, range q ⊆ W → basedPath δ q ∈ H) :
      Local (changeBasings δ u) H W := by
    intro x y q hq
    have e := l (((p x).symm.trans q).trans (p y)) (by
      rw [Path.trans_range,Path.trans_range,Path.symm_range]
      exact union_subset (union_subset (pw x (path_source_in hq)) hq) (pw y (path_target_in hq)))
    rw [basedPath_mul,basedPath_mul,path_symm,← mul_assoc] at e
    rw [basedPath_change]
    exact e
  exact all_local ha ca hb cb cov _ H (loc pa la) (loc pb lb)

section Maps
variable {D : Body 3} {M N : Four}

def root (D : Body 3) (M : Four) (d : D.pts ⊆ M.pts) : Four :=
  { M with base := ⟨D.base.val,d D.base.property⟩ }

def inclusion {R S : Region} (h : R ⊆ S) : C(R,S) :=
  ⟨fun x => ⟨x.val,h x.property⟩,continuous_subtype_val.subtype_mk _⟩

def inlet (d : D.pts ⊆ M.pts) : Emb D (root D M d) :=
  ⟨id,(FundamentalGroupoid.map (inclusion d)).mapEnd D.obj,.incl d,
    inclusion d,fun _ => rfl,Iso.refl _,fun _ => Iso.refl_conj _⟩

def point (d : D.pts ⊆ X.pts) : X.pts := ⟨D.base.val,d D.base.property⟩

def outlet (δ : Basings X) (d : D.pts ⊆ M.pts) (m : M.pts ⊆ X.pts) : Emb (root D M d) X :=
  ⟨id,(δ (point (d.trans m))).conj.toMonoidHom.comp
    ((FundamentalGroupoid.map (inclusion m)).mapEnd (root D M d).obj),
    .incl m,inclusion m,fun _ => rfl,δ (point (d.trans m)),fun _ => rfl⟩

theorem commute (δ : Basings X) (d : D.pts ⊆ M.pts) (e : D.pts ⊆ N.pts)
    (m : M.pts ⊆ X.pts) (n : N.pts ⊆ X.pts) (g : D.π) :
    (outlet δ d m).π ((inlet d).π g) = (outlet δ e n).π ((inlet e).π g) := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  have e : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = g := by
    apply End.ext
    exact hp
  rw [← e]
  rfl

theorem loop_range (δ : Basings X) (d : D.pts ⊆ M.pts) (m : M.pts ⊆ X.pts)
    (p : Path (point (d.trans m)) (point (d.trans m)))
    (hp : range p ⊆ Subtype.val ⁻¹' M.pts) : basedPath δ p ∈ (outlet δ d m).π.range := by
  let q : Path (root D M d).base (root D M d).base :=
    ⟨⟨fun t => ⟨(p t).val,hp ⟨t,rfl⟩⟩,
      (continuous_subtype_val.comp p.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun y : X.pts => y.val) p.source),Subtype.ext (congrArg (fun y : X.pts => y.val) p.target)⟩
  exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q),rfl⟩

theorem pieces {k : ℕ} {M : Body k} (m : M.pts ⊆ X.pts) :
    LocallyPathConnectedSpace ↥(Subtype.val ⁻¹' M.pts : Set X.pts) ∧
    IsPathConnected (Subtype.val ⁻¹' M.pts : Set X.pts) := by
  let e := SmoothCoverOn.asSubtype (U := M.pts) m (fun _ _ => Iff.rfl)
  let _ := M.locallyPathConnected
  exact ⟨e.locallyPathConnectedSpace,isPathConnected_iff_pathConnectedSpace.mpr
    e.pathConnectedSpace⟩

theorem surj (d : D.pts ⊆ M.pts) (e : D.pts ⊆ N.pts) (m : M.pts ⊆ X.pts)
    (n : N.pts ⊆ X.pts) (hm : IsClosed (Subtype.val ⁻¹' M.pts : Set X.pts))
    (hn : IsClosed (Subtype.val ⁻¹' N.pts : Set X.pts))
    (hu : X.pts = M.pts ∪ N.pts) (he : D.pts = M.pts ∩ N.pts) (δ : Basings X)
    (hs : Surjective (inlet d).π) : Surjective (outlet δ e n).π := by
  obtain ⟨cm,pm⟩ := pieces m
  obtain ⟨cn,pn⟩ := pieces n
  have pc := (pieces (d.trans m)).2
  rw [he,preimage_inter] at pc
  refine generate hm cm hn cn (fun s => hu.le s.property) pm pn pc
    (point (d.trans m)) ⟨d D.base.property,e D.base.property⟩ δ _ ?_ (loop_range δ e n)
  intro p hp
  obtain ⟨a,ha⟩ := loop_range δ d m p hp
  obtain ⟨z,rfl⟩ := hs a
  exact ⟨(inlet e).π z,(commute δ d e m n z).symm.trans ha⟩

end Maps

open KnotUnits Stereo

def fold (x : V) : V := pt (x 0) (x 1) |x 2| (x 3) (x 4)

theorem fold_continuous : Continuous fold := by
  apply continuous_pi
  intro i
  unfold fold pt
  split_ifs <;> fun_prop

theorem fold_id {x : V} (hx : x ∈ plus) : fold x = x := by
  rw [fold,abs_of_nonneg (plus_iff.mp hx).2]
  exact unpack hx.1.1

theorem fold_map {ι : Type} (t : ι → ℝ) :
    MapsTo fold (sphere 4 \ omitted t) (plus \ omitted t) := by
  intro x h
  rcases Relative.union.ge h.1 with ha|hb
  · rw [fold_id ha]
    exact ⟨ha,h.2⟩
  · rw [fold,abs_of_nonpos (minus_iff.mp hb).2]
    exact mirror_in ⟨hb,h.2⟩

theorem fold_inj {ι : Type} {t : ι → ℝ} {N : Four}
    (hX : X.pts = sphere 4 \ omitted t) (hN : N.pts = plus \ omitted t)
    (j : Emb N X) (hj : j.f = id) : Injective j.π := by
  obtain ⟨p,hp⟩ := Induces.exists_of_continuous X N fold_continuous.continuousOn
    (by rw [hX,hN]; exact fold_map t)
  have a := hp.comp j.induced
  rw [hj,comp_id] at a
  have b := a.congr (g := id) (fun _ h => fold_id (hN.le h).1)
  exact fun _ _ he => (b.bijective_of_diff (IsDiff.id _)).1 (congrArg p he)

end Brunnian.Relative.ClosedSplit

namespace Brunnian.Relative

open Set Function ClosedSplit

/-- Positive inclusion on π₁ by subdivision and the actual continuous fold.
Neither Seifert–van Kampen nor a collar of the hypersurface is required. -/
theorem positive_iso_closed {ι : Type} [Finite ι] {t : ι → ℝ}
    (models : TubedComplementModels) (positive : PositiveDisks (fun i => front (t i)))
    {O : Four} (hO : O.pts = sphere 4 \ omitted t) :
    ∃ (B : Four) (j : Emb B O), B.pts = plus \ omitted t ∧
      bd4 B.pts = equator \ omitted t ∧ j.f = id ∧ Bijective j.π := by
  obtain ⟨B,D,hB,hD,hb⟩ := models positive positive.local_front
  rw [removed_front] at hB
  rw [removed_edge] at hD
  obtain ⟨A,hA,_⟩ := reflected_model hB hD hb
  have hu : O.pts = A.pts ∪ B.pts := by
    rw [hA,hB,hO,union_comm,← union_sdiff_distrib,union]
  have he : D.pts = A.pts ∩ B.pts := by
    rw [hA,hB,hD,equator,inter_comm plus minus]
    ext z
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2,h.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩⟩
  have cl {M : Region} (hm : IsClosed M) :
      IsClosed (Subtype.val ⁻¹' (M \ omitted t) : Set O.pts) := by
    have eq : (Subtype.val ⁻¹' (M \ omitted t) : Set O.pts) = Subtype.val ⁻¹' M := by
      ext z
      exact ⟨fun h => h.1,fun h => ⟨h,(hO.le z.property).2⟩⟩
    rw [eq]
    exact hm.preimage continuous_subtype_val
  have d := he.le.trans inter_subset_left
  have e := he.le.trans inter_subset_right
  have m : A.pts ⊆ O.pts := subset_union_left.trans hu.ge
  have n : B.pts ⊆ O.pts := subset_union_right.trans hu.ge
  let δ := Bing.someBasings O
  let j := outlet δ e n
  refine ⟨root D B e,j,hB,hb.trans hD,rfl,fold_inj (N := root D B e) hO hB j rfl,?_⟩
  exact surj d e m n (by rw [hA]; exact cl closed_minus)
    (by rw [hB]; exact cl closed_plus) hu he δ (lower_surj (A := root D A d) hA hD (inlet d) rfl)

end Brunnian.Relative
