module

public import Brunnian.Atlas.MotionTrack

/-!
# Relative ambient isotopies in charts

The tracks are mutual inverses on the entire product. Every time
slice is a homeomorphism, and every slice of a smooth motion is a
diffeomorphism in the original atlas.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Atlas
open Set Function Topology

variable {n m k : ℕ} {E F G : Type}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {A : Atlas n E} {B : Atlas m F} {C : Atlas k G}
    {f : Times × E → Times × F} {g : Times × F → Times × G}

theorem smoothTrack_id (A : Atlas n E) : A.SmoothTrack A id := by
  refine ⟨continuous_id,fun i j => ?_⟩
  obtain ⟨u,hu,eu⟩ := A.transition i j
  refine ⟨timeLift u,(timeLift_smooth hu).mono ?_,fun z hz => Prod.ext rfl (eu z.2 hz)⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z.1.property,z.2,hz,rfl⟩

theorem trackCoord_inj (A : Atlas n E) (i : E) :
    InjOn (A.trackCoord i) (A.trackSource i) := by
  intro x hx y hy h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
    ((A.chart i).injOn hx hy (Subtype.ext (congrArg Prod.snd h)))

/-- Read an open subset in the coordinates of a given product chart. -/
theorem trackCoord_open (A : Atlas n E) (i : E) {U : Set (Times × E)} (hu : IsOpen U) :
    ∃ V, IsOpen V ∧ ∀ z ∈ A.trackSource i, A.trackCoord i z ∈ V ↔ z ∈ U := by
  let q : Times × (A.chart i).source → Times × E := Prod.map id Subtype.val
  have hq : Continuous q := continuous_id.prodMap continuous_subtype_val
  have ht : IsEmbedding (fun t : Times => (t : ℝ)) := IsEmbedding.subtypeVal
  have hv : IsEmbedding (fun y : (A.chart i).source => A.coord i y) :=
    IsEmbedding.subtypeVal.comp
      (IsEmbedding.subtypeVal.comp (A.chart i).toHomeomorphSourceTarget.isEmbedding)
  have h : IsEmbedding (A.trackCoord i ∘ q) := ht.prodMap hv
  obtain ⟨V,hV,e⟩ := h.isInducing.isOpen_iff.mp (hu.preimage hq)
  refine ⟨V,hV,fun z hz => ?_⟩
  exact Set.ext_iff.mp e (z.1,⟨z.2,hz⟩)

/-- Composition uses the middle chart around the image of each point. -/
theorem SmoothTrack.comp (hg : B.SmoothTrack C g) (hf : A.SmoothTrack B f) :
    A.SmoothTrack C (g ∘ f) := by
  refine ⟨hg.1.comp hf.1,fun i j => ?_⟩
  let _ : Nonempty (Times × E) := ⟨(0,i)⟩
  let R := A.trackOverlap C (g ∘ f) i j
  let p := invFunOn (A.trackCoord i) (A.trackSource i)
  have hp : LeftInvOn p (A.trackCoord i) (A.trackSource i) :=
    (A.trackCoord_inj i).leftInvOn_invFunOn
  refine ⟨C.trackCoord j ∘ g ∘ f ∘ p,?_,fun z hz => ?_⟩
  · apply SmoothOn.of_local
    rintro _ ⟨x,hx,rfl⟩
    let l := (f x).2
    obtain ⟨U,hU,eU⟩ := A.trackCoord_open i ((B.trackSource_open l).preimage hf.1)
    refine ⟨U,hU,(eU x hx.1).mpr (B.center l),?_⟩
    obtain ⟨u,hu,eu⟩ := hf.2 i l
    obtain ⟨v,hv,ev⟩ := hg.2 l j
    have hu' := hu.mono (show A.trackCoord i '' R ∩ U ⊆
        A.trackCoord i '' A.trackOverlap B f i l by
      rintro _ ⟨⟨z,hz,rfl⟩,hzU⟩
      exact mem_image_of_mem _ ⟨hz.1,(eU z hz.1).mp hzU⟩)
    refine (hv.comp hu' ?_).congr ?_
    · rintro _ ⟨⟨z,hz,rfl⟩,hzU⟩
      have hzl : f z ∈ B.trackSource l := (eU z hz.1).mp hzU
      rw [eu z ⟨hz.1,hzl⟩]
      exact mem_image_of_mem _ ⟨hzl,hz.2⟩
    · rintro _ ⟨⟨z,hz,rfl⟩,hzU⟩
      have hzl : f z ∈ B.trackSource l := (eU z hz.1).mp hzU
      simp only [comp_apply,hp hz.1,eu z ⟨hz.1,hzl⟩,ev (f z) ⟨hzl,hz.2⟩]
  · simp only [comp_apply,hp hz.1]

theorem SmoothTrack.slice (hf : A.SmoothTrack B f) (t : Times) :
    A.Smooth B (fun x => (f (t,x)).2) univ := by
  refine ⟨(continuous_snd.comp (hf.1.comp
    (continuous_const.prodMk continuous_id))).continuousOn,fun i j => ?_⟩
  let S := A.overlap B (fun x => (f (t,x)).2) univ i j
  obtain ⟨u,hu,eu⟩ := hf.2 i j
  have ht : SmoothOn (fun v : V => (t.val,v)) (A.coord i '' S) :=
    .of_contDiff (contDiff_const.prodMk contDiff_id)
  have hu' := hu.comp ht (by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(t,x),⟨hx.1.2,hx.2⟩,rfl⟩)
  refine ⟨Prod.snd ∘ u ∘ (fun v => (t.val,v)),
    (SmoothOn.of_contDiff contDiff_snd).comp hu' (mapsTo_univ _ _),fun x hx => ?_⟩
  exact congrArg Prod.snd (eu (t,x) ⟨hx.1.2,hx.2⟩)

variable {s : Bool} {R : Set E}

theorem TrackMap.comp {u v : Times × E → Times × E} (hv : A.TrackMap s v)
    (hu : A.TrackMap s u) : A.TrackMap s (v ∘ u) :=
  ⟨fun z => (hv.level (u z)).trans (hu.level z),hv.continuous.comp hu.continuous,
    fun hs => (hv.smooth hs).comp (hu.smooth hs)⟩

/-- An invertible motion starting at the identity and fixing R throughout. -/
structure Motion (A : Atlas n E) (s : Bool) (R : Set E) where
  F : Times × E → Times × E
  G : Times × E → Times × E
  forward : A.TrackMap s F
  backward : A.TrackMap s G
  left : LeftInverse G F
  right : LeftInverse F G
  start : ∀ x, F (0,x) = (0,x)
  fixed : ∀ t, ∀ x ∈ R, F (t,x) = (t,x)

namespace Motion
variable (H K : A.Motion s R)

theorem ext (h : ∀ z, H.F z = K.F z) : H = K := by
  have hf := funext h
  have hg : H.G = K.G := by
    funext z
    apply H.left.injective
    rw [H.right,h,K.right]
  cases H
  cases K
  congr

def refl (A : Atlas n E) (s : Bool) (R : Set E) : A.Motion s R :=
  ⟨id,id,⟨fun _ => rfl,continuous_id,fun _ => A.smoothTrack_id⟩,
    ⟨fun _ => rfl,continuous_id,fun _ => A.smoothTrack_id⟩,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

def symm : A.Motion s R where
  F := H.G
  G := H.F
  forward := H.backward
  backward := H.forward
  left := H.right
  right := H.left
  start x := by
    have h := H.left (0,x)
    rwa [H.start] at h
  fixed t x hx := by
    have h := H.left (t,x)
    rwa [H.fixed t x hx] at h

def comp : A.Motion s R where
  F := H.F ∘ K.F
  G := K.G ∘ H.G
  forward := H.forward.comp K.forward
  backward := K.backward.comp H.backward
  left := fun z => (congrArg K.G (H.left (K.F z))).trans (K.left z)
  right := fun z => (congrArg H.F (K.right (H.G z))).trans (H.right z)
  start x := (congrArg H.F (K.start x)).trans (H.start x)
  fixed t x hx := (congrArg H.F (K.fixed t x hx)).trans (H.fixed t x hx)

def forget : A.Motion false R :=
  ⟨H.F,H.G,⟨H.forward.level,H.forward.continuous,by simp⟩,
    ⟨H.backward.level,H.backward.continuous,by simp⟩,H.left,H.right,H.start,H.fixed⟩

def atTime (t : Times) (x : E) : E := (H.F (t,x)).2

def last : E → E := H.atTime 1

theorem at_time (t : Times) (x : E) : H.F (t,x) = (t,H.atTime t x) :=
  Prod.ext (H.forward.level _) rfl

theorem comp_atTime (t : Times) : (H.comp K).atTime t = H.atTime t ∘ K.atTime t := by
  funext x
  change (H.F (K.F (t,x))).2 = _
  rw [K.at_time]
  rfl

theorem left_atTime (t : Times) : LeftInverse (H.symm.atTime t) (H.atTime t) := by
  intro x
  have h := H.left (t,x)
  rw [H.at_time] at h
  exact congrArg Prod.snd h

def homeo (t : Times) : E ≃ₜ E :=
  ⟨⟨H.atTime t,H.symm.atTime t,H.left_atTime t,H.symm.left_atTime t⟩,
   continuous_snd.comp (H.forward.continuous.comp (continuous_const.prodMk continuous_id)),
   continuous_snd.comp (H.backward.continuous.comp (continuous_const.prodMk continuous_id))⟩

theorem diff (D : A.Motion true R) (t : Times) :
    A.Diffeomorphism A (D.atTime t) univ univ := by
  have onto : Surjective (D.atTime t) := (D.homeo t).surjective
  refine ⟨⟨mapsTo_univ _ _,(D.forward.smooth rfl).slice t,
    D.symm.atTime t,fun x _ => D.left_atTime t x,?_⟩,surjOn_univ.mpr onto⟩
  rw [image_univ,onto.range_eq]
  exact (D.backward.smooth rfl).slice t

end Motion
end Brunnian.Classifying.Atlas
