module

public import Brunnian.Cyclic.Meridians
public import Brunnian.Links.Characters
public import Brunnian.Links.PuncturedTube
public import Brunnian.Appendix.Complement
public import Brunnian.Links.Comparison
public import Mathlib.Algebra.Group.Int.TypeTags

/-!
# Meridians as an intrinsic peripheral system

For a diffeomorphism of compact exteriors the faces themselves determine the
peripheral classes. For open complements we pull a compact set back and
take a small parallel copy of a seam. A radial homotopy places its image
in a target seam. A split character on each meridian rules out nonunit
powers. We include a shorter proof assuming a free meridian basis.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits
namespace PeripheralEnds

variable {M N : Four} {u v : V → V} {x y : M.π} {m : ℕ}

/-- All basings and either orientation of one peripheral generator. -/
theorem all_meridians (h : Meridian M u x) :
    Meridian M u y ↔ ∃ w : M.π, Signed y (w * x * w⁻¹) := by
  obtain ⟨B,b,f,hB,hb,rfl⟩ := h
  constructor
  · rintro ⟨A,a,e,hA,ha,rfl⟩
    let t := Emb.incl A B (hA.trans hB.symm).le
    have bt : Bijective t.π := t.bijective (by
      change IsDiff id A.pts B.pts
      rw [hA,hB]
      exact .id _)
    have eq : EqOn (b.comp t).f a.f A.pts :=
      fun _ hz => (hb (hA.le hz)).trans (ha (hA.le hz)).symm
    obtain ⟨w,hw⟩ := ((b.comp t).induced.congr eq).conjugate a.induced
    refine ⟨w,?_⟩
    rw [hw]
    exact ((cyclic_sign (e.trans (t.equiv bt)) f).map b.π).map (MulAut.conj w)
  · rintro ⟨w,h⟩
    let j : Emb B M := ⟨b.f,_,b.emb,b.induced.conj w⟩
    rcases h with e | e
    · exact ⟨B,j,f,hB,hb,e.symm⟩
    · exact ⟨B,j,(MulEquiv.inv Zed).trans f,hB,hb,by rw [e]; simp [j,mul_assoc]⟩

theorem meridian_iff (e : M.π ≃* N.π) (h : Meridian M u x)
    (k : Meridian N v (e x)) :
    Meridian M u y ↔ Meridian N v (e y) := by
  rw [all_meridians h,all_meridians k]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨e w,by simpa only [map_mul,map_inv] using hw.map e⟩
  · rintro ⟨w,hw⟩
    obtain ⟨g,rfl⟩ := e.surjective w
    exact ⟨g,(Signed.map_iff e).mp (by simpa only [map_mul,map_inv] using hw)⟩

theorem permute {a b : Fin m → V → V} (e : M.π ≃* N.π)
    (c : FreeGroup (Fin m) ≃* M.π) (hc : MeridianBasis M a c)
    (k : ∀ i, ∃ j, Meridian N (b j) (e (c (FreeGroup.of i)))) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i z, Meridian M (a i) z ↔ Meridian N (b (σ i)) (e z) := by
  choose p hp using k
  have h : Injective p := by
    intro i j he
    have hi := hp i
    rw [he] at hi
    exact axisBasis_eq_of_signed
      ((Signed.map_iff (c.trans e).abelianizationCongr).mp (hi.homology_signed (hp j)))
  exact ⟨Equiv.ofBijective p ⟨h,Finite.injective_iff_surjective.mp h⟩,
    fun i _ => meridian_iff e (hc i) (hp i)⟩

theorem meridian_from_power (h : Meridian M u y) (p : BasisElement x)
    {n : ℤ} (e : y ^ n = x) : Meridian M u x := by
  obtain ⟨k,b,i,rfl⟩ := p
  let χ := (FreeGroup.lift (fun _ : Fin k => zGen)).comp b.symm.toMonoidHom
  have eq := congrArg χ e
  rw [map_zpow,show χ (b (FreeGroup.of i)) = zGen by simp [χ]] at eq
  have he : (χ y).toAdd * n = 1 := (Int.toAdd_zpow (χ y) n).symm.trans
    (congrArg Multiplicative.toAdd eq)
  have hn : n ∣ 1 := ⟨_,he.symm.trans (mul_comm _ _)⟩
  rw [← e,all_meridians h]
  refine ⟨1,?_⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hn) with rfl|rfl <;> simp [Signed]

open Round Radial

variable {ι : Type} (C : LinkData ι)

/-- A seam lying in a punctured tube represents a power of a conjugate
of the target meridian. The radial projection is only continuous. -/
theorem peripheral_power (j : ι) {A : Body 3} (a : Emb A C.O)
    (e : Zed ≃* A.π) (hA : A.pts = seam)
    (sub : MapsTo a.f A.pts (C.u j '' (cap \ belt))) :
    ∃ (x : C.O.π) (n : ℤ), Meridian C.O (C.u j) x ∧ x ^ n = a.π (e zGen) := by
  have t : IsEmb (C.u j) (cap \ belt) C.O.pts :=
    (C.tubes.emb j).restrict sdiff_subset (fun _ h => C.punctured j h)
  obtain ⟨r,hr,_,kr⟩ := t.onto_image.inverse_exists
  let f := r ∘ a.f
  have h : MapsTo f A.pts (cap \ belt) := hr.maps.comp sub
  have c : ContinuousOn f A.pts := hr.smooth.continuousOn.comp a.emb.smooth.continuousOn sub
  let g := toSeam ∘ f
  have hg : MapsTo g A.pts A.pts := fun _ hz => hA.ge (seam_map (h hz))
  have cg : ContinuousOn g A.pts := seam_cont.comp c h
  obtain ⟨φ,hφ⟩ := Induces.exists_of_continuous A A cg hg
  have s : seam ⊆ cap \ belt := by
    intro z hz
    have d := standard_shapes.capFace.ge hz
    exact ⟨d.1,fun b => d.2 (standard_shapes.beltInt b)⟩
  let b := Emb.ofMap A C.O (t.restrict (hA.le.trans s) (fun _ h => t.maps (s (hA.le h))))
  have u : MapsTo (b.f ∘ g) A.pts C.O.pts := b.emb.maps.comp hg
  have cu : ContinuousOn (b.f ∘ g) A.pts := b.emb.smooth.continuousOn.comp cg hg
  let F : C(A.pts,C.O.pts) := ⟨u.restrict _ _ _,cu.domRestrict.subtype_mk _⟩
  have m (z : unitInterval × A.pts) : C.u j (pathToSeam z.1.val (f z.2.val)) ∈ C.O.pts :=
    t.maps (path_maps z.1.property (h z.2.property))
  have hom : a.emb.map.Homotopic F := by
    refine ⟨⟨⟨fun z => ⟨_,m z⟩,?_⟩,?_,?_⟩⟩
    · apply Continuous.subtype_mk
      exact t.smooth.continuousOn.comp_continuous (path_cont c h)
        (fun z => path_maps z.1.property (h z.2.property))
    · intro z
      apply Subtype.ext
      change C.u j (pathToSeam 0 (f z.val)) = a.f z.val
      rw [path_start (h z.property)]
      exact kr (sub z.property)
    · intro z
      apply Subtype.ext
      change C.u j (pathToSeam 1 (f z.val)) = C.u j (toSeam (f z.val))
      rw [path_end]
  have ai : Induces A C.O (b.f ∘ g) a.π := by
    obtain ⟨G,hG,q⟩ := a.induced
    have eq : G = a.emb.map := ContinuousMap.ext fun z => Subtype.ext (hG z)
    subst G
    exact ⟨F,fun _ => rfl,q.transport
      (CategoryTheory.asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso hom.some))⟩
  obtain ⟨w,hw⟩ := (b.induced.comp hφ).conjugate ai
  obtain ⟨n,hn⟩ := cyclic_generated e (φ (e zGen))
  let l : Emb A C.O := ⟨b.f,_,b.emb,b.induced.conj w⟩
  have mer : Meridian C.O (C.u j) (l.π (e zGen)) := ⟨A,l,e,hA,fun _ _ => rfl,rfl⟩
  exact ⟨_,n,mer,by rw [← map_zpow,hn]; exact (hw _).symm⟩

/-- A primitive generator represented on an arbitrary hypersurface of
a punctured tube must generate the same peripheral subgroup up to basing.
The radial projection of the hypersurface is only a continuous map. -/
theorem meridian_of_punctured (j : ι) {A : Body 3} (a : Emb A C.O)
    (e : Zed ≃* A.π) (hA : A.pts = seam) (prim : BasisElement (a.π (e zGen)))
    (sub : MapsTo a.f A.pts (C.u j '' (cap \ belt))) :
    Meridian C.O (C.u j) (a.π (e zGen)) := by
  obtain ⟨x,n,h,hn⟩ := peripheral_power C j a e hA sub
  exact meridian_from_power h prim (n := n) hn

variable {D E : LinkData (Fin m)}

/-- An escaping family of parallel seams is eventually contained in one
punctured target tube. Compactness is applied to the pullback exterior. -/
theorem escapes (P : LinkShapes) (k : Emb D.O E.O) (d : IsDiff k.f D.O.pts E.O.pts)
    (i : Fin m) :
    ∃ (j : Fin m) (t : ℝ), 0 < t ∧ t ≤ 1 ∧
      MapsTo (k.f ∘ D.u i ∘ shrink t) seam (E.u j '' (cap \ belt)) := by
  obtain ⟨r,hr,lr,_⟩ := d.inverse_exists
  have sub := E.exterior_open P.capFace
  have closed : IsClosed (r '' E.X.pts) :=
    (IsCompact.image_of_continuousOn E.compact (hr.smooth.continuousOn.mono sub)).isClosed
  have dis : Disjoint (D.u i '' belt) (r '' E.X.pts) := by
    refine disjoint_left.mpr ?_
    rintro _ h ⟨x,hx,rfl⟩
    exact (D.Opts.le (hr.maps (sub hx))).2 (mem_iUnion.mpr ⟨i,h⟩)
  obtain ⟨t,hp,hl,off⟩ := Radial.radius P (D.tubes.emb i) closed dis
  let a := k.f ∘ D.u i ∘ shrink t
  have ma : MapsTo (D.u i ∘ shrink t) seam D.O.pts :=
    fun _ hz => D.punctured i (parallel ⟨hp.le,hl⟩ hp hz)
  have b : MapsTo a seam E.O.pts := k.emb.maps.comp ma
  have c : ContinuousOn a seam := k.emb.smooth.continuousOn.comp
    (((D.tubes.emb i).comp (Radial.emb hp hl)).smooth.continuousOn.mono seam_subset_cap) ma
  have ra : a '' seam ⊆ ⋃ j, E.u j '' cap := by
    rintro _ ⟨z,hz,rfl⟩
    by_contra h
    have hx : a z ∈ E.X.pts := E.Xpts.ge ⟨(E.Opts.le (b hz)).1,
      fun e => h (iUnion_mono (fun j => image_mono inside_subset) e)⟩
    exact disjoint_left.mp off ⟨z,seam_subset_cap hz,rfl⟩ ⟨_,hx,lr (ma hz)⟩
  obtain ⟨j,hj⟩ := Appendix.subset_member_of_connected
    (fun j => ((E.tubes.pieces compact_cap).compact j).isClosed)
    E.tubes.disjoint (connected_seam.image a c) ra
  refine ⟨j,t,hp,hl,?_⟩
  intro z hz
  obtain ⟨y,hy,e⟩ := hj ⟨z,hz,rfl⟩
  exact ⟨y,⟨hy,fun w => (E.Opts.le (b hz)).2 (mem_iUnion.mpr ⟨j,y,w,e⟩)⟩,e⟩

/-- Intrinsic peripheral conjugacy classes for the open complements with
a free meridian basis. No extension of the diffeomorphism to a compact
exterior, or ambient diffeomorphism, is assumed. -/
theorem open_meridians (P : LinkShapes) (c : FreeGroup (Fin m) ≃* D.O.π)
    (hc : MeridianBasis D.O D.u c) (k : Emb D.O E.O) (d : IsDiff k.f D.O.pts E.O.pts) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i z,
      Meridian D.O (D.u i) z ↔ Meridian E.O (E.u (σ i)) (k.π z) := by
  let e := k.equiv (k.bijective d)
  apply permute e c hc
  intro i
  obtain ⟨j,t,hp,hl,h⟩ := escapes P k d i
  refine ⟨j,?_⟩
  obtain ⟨A,a,q,hA,ha,eq⟩ := (D.parallel_meridian i (hc i) hp hl).map k
  have prim : BasisElement (a.π (q zGen)) := by rw [eq]; exact ⟨m,c.trans e,i,rfl⟩
  rw [show e (c (FreeGroup.of i)) = a.π (q zGen) from eq.symm]
  exact meridian_of_punctured E j a q hA prim (fun z hz => by
    rw [ha (hA.le hz)]
    exact h (hA.le hz))

/-- The permutation for a compact exterior can be read directly from the
boundary components, without any assumption about the complement group. -/
theorem compact_meridians (k : Emb D.X E.X) (d : IsDiff k.f D.X.pts E.X.pts) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i z,
      Meridian D.X (D.u i) z ↔ Meridian E.X (E.u (σ i)) (k.π z) := by
  have face : k.f '' (⋃ i, D.u i '' seam) = ⋃ j, E.u j '' seam := by
    rw [← D.boundary,← E.boundary]
    exact d.image_edge 4
  have piece := E.tubes.pieces compact_cap
  have fwd (i : Fin m) : ∃ j, k.f '' (D.u i '' seam) ⊆ E.u j '' seam := by
    have sub : k.f '' (D.u i '' seam) ⊆ ⋃ j, E.u j '' seam :=
      (image_mono (subset_iUnion (fun i => D.u i '' seam) i)).trans face.le
    have conn := (connected_seam.image _ (D.peripheral i).smooth.continuousOn).image k.f
      (k.emb.smooth.continuousOn.mono (D.peripheral i).maps.image_subset)
    obtain ⟨j,hj⟩ := Appendix.subset_member_of_connected (fun j => (piece.compact j).isClosed)
      piece.disjoint conn (sub.trans (iUnion_mono fun _ => image_mono seam_subset_cap))
    refine ⟨j,?_⟩
    intro y hy
    obtain ⟨l,hl⟩ := mem_iUnion.mp (sub hy)
    exact (piece.index (image_mono seam_subset_cap hl) (hj hy)) ▸ hl
  choose p hp using fwd
  have pre (j : Fin m) {y : V} (hy : y ∈ E.u j '' seam) :
      ∃ i, p i = j ∧ y ∈ k.f '' (D.u i '' seam) := by
    obtain ⟨x,hx,rfl⟩ := face.ge (mem_iUnion.mpr ⟨j,hy⟩)
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨i,piece.index (image_mono seam_subset_cap (hp i ⟨x,hi,rfl⟩))
      (image_mono seam_subset_cap hy),x,hi,rfl⟩
  have surj : Surjective p := by
    intro j
    obtain ⟨z,hz⟩ := connected_seam.nonempty
    obtain ⟨i,e,_⟩ := pre j (show E.u j z ∈ E.u j '' seam from ⟨z,hz,rfl⟩)
    exact ⟨i,e⟩
  have inj : Injective p := Finite.injective_iff_surjective.mpr surj
  refine ⟨Equiv.ofBijective p ⟨inj,surj⟩,fun i z => ?_⟩
  have eq : k.f '' (D.u i '' seam) = E.u (p i) '' seam := by
    refine (hp i).antisymm ?_
    intro y hy
    obtain ⟨l,el,hl⟩ := pre (p i) hy
    exact inj el ▸ hl
  obtain ⟨r,hr,he⟩ := coordinates_of_images (D.peripheral i) (E.peripheral (p i)) d eq
  obtain ⟨s,hs,_,hrs⟩ := hr.inverse_exists
  constructor
  · intro h
    exact (((h.map k).congr he).reparam hs).congr (fun z hz => congrArg (E.u (p i)) (hrs hz))
  · intro h
    have hx := Meridian.reflect k (k.bijective d) he (D.peripheral i) (h.reparam hr)
    exact (k.equiv (k.bijective d)).symm_apply_apply z ▸ hx

theorem meridian_from_character (h : Meridian M u y)
    (χ : M.π →* Zed) (one : χ x = zGen)
    {n : ℤ} (e : y ^ n = x) : Meridian M u x := by
  have eq := congrArg χ e
  rw [map_zpow,one] at eq
  have he : (χ y).toAdd * n = 1 := (Int.toAdd_zpow (χ y) n).symm.trans
    (congrArg Multiplicative.toAdd eq)
  have hn : n ∣ 1 := ⟨_,he.symm.trans (mul_comm _ _)⟩
  rw [← e,all_meridians h]
  refine ⟨1,?_⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hn) with rfl|rfl <;> simp [Signed]

/-- Every open-complement diffeomorphism preserves the entire system
of meridian conjugacy classes up to inversion and permutation. -/
theorem intrinsic_open_meridians (L : LinkShapes)
    (ad : MeridianDuality) (k : Emb D.O E.O) (d : IsDiff k.f D.O.pts E.O.pts) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i z,
      Meridian D.O (D.u i) z ↔ Meridian E.O (E.u (σ i)) (k.π z) := by
  let e := k.equiv (k.bijective d)
  choose x χ mer one zero using dual_character ad D
  have get (i : Fin m) : ∃ j, Meridian E.O (E.u j) (e (x i)) := by
    obtain ⟨j,t,hp,hl,h⟩ := escapes L k d i
    refine ⟨j,?_⟩
    obtain ⟨A,a,q,hA,ha,eq⟩ := (D.parallel_meridian i (mer i) hp hl).map k
    obtain ⟨y,n,hy,hn⟩ := peripheral_power E j a q hA (fun _ hz => by
      rw [ha (hA.le hz)]
      exact h (hA.le hz))
    exact meridian_from_character hy ((χ i).comp e.symm.toMonoidHom)
      (by simp [one]) (hn.trans eq)
  choose p hp using get
  have iff' (i : Fin m) (z : D.O.π) :
      Meridian D.O (D.u i) z ↔ Meridian E.O (E.u (p i)) (e z) :=
    meridian_iff e (mer i) (hp i)
  have inj : Injective p := by
    intro i j hij
    by_contra hne
    have z := zero i j (Ne.symm hne) (x i) ((iff' j _).mpr (hij ▸ hp i))
    exact zGen_ne ((one i).symm.trans z)
  exact ⟨Equiv.ofBijective p ⟨inj,Finite.injective_iff_surjective.mp inj⟩,iff'⟩

end PeripheralEnds
end Brunnian
