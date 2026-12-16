module

public import Brunnian.Cyclic.Submanifold
public import Brunnian.Cyclic.Invariance
public import Brunnian.Finite.Embed

/-!
# Restriction of cyclic surgery

The direction of restriction is contravariant. The lifted embedding has
an isomorphism on fundamental groups by the explicit range computation.
After moving the framed circle we use the two quotient maps, with basings,
to prove the corresponding assertion after surgery.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

/-- Lemma 4.3 needs neither the classification of doubles nor a theorem
about orientability of all connected sums. -/
structure PullbackInputs : Prop where
  covers : CoverInputs
  interior : ∀ {X Y : Four} (i : Emb X Y), MapsTo i.f (int4 X.pts) (int4 Y.pts)
  orientCover : ∀ {X Y : Four} (_p : Cover X Y), Orientable Y.pts → Orientable X.pts
  surgery : SurgeryInputs
  extension : CapExtension
  position : RealizeCircles
  motion : MotionInputs

structure RestrictionInputs : Prop where
  covers : CoverInputs
  dimension : DimensionInputs
  surgery : SurgeryInputs
  extension : CapExtension
  position : RealizeCircles
  motion : MotionInputs

theorem RestrictionInputs.pullback (P : RestrictionInputs) : PullbackInputs :=
  ⟨P.covers, P.dimension.interior, P.dimension.orientCover, P.surgery, P.extension,
    P.position, P.motion⟩

variable {M N U T : Four} {d : ℕ}

/-- Isomorphism on the lifted fundamental groups. -/
theorem lifted_iso (C : CoverInputs) (a : Emb M N) (ha : Bijective a.π)
    (p : Cover U N) (q : Cover T M) (b : Emb T U)
    (hf : p.π.comp b.π = a.π.comp q.π)
    (hr : q.π.range = p.π.range.comap a.π) : Bijective b.π := by
  constructor
  · intro x y he
    apply C.injective q
    apply ha.1
    change a.π.comp q.π x = a.π.comp q.π y
    rw [← hf, MonoidHom.comp_apply, MonoidHom.comp_apply, he]
  · intro y
    obtain ⟨x,hx⟩ := ha.2 (p.π y)
    have h : x ∈ q.π.range := by
      rw [hr,Subgroup.mem_comap,hx]
      exact ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := h
    refine ⟨z,C.injective p ?_⟩
    exact (DFunLike.congr_fun hf z).trans hx

theorem CanOperate.pullback (P : PullbackInputs) (a : Emb M N)
    (ha : Bijective a.π) (ho : Orientable M.pts) {x : M.π}
    (h : CanOperate N (a.π x)) : CanOperate M x := by
  obtain ⟨u,hu,hx⟩ := realize_one P.position ho x
  have ht : IsEmb (a.f ∘ u) handle (int4 N.pts) :=
    (a.emb.restrict inside_subset (P.interior a)).comp hu
  obtain ⟨Y,r,w,p,hr,hc,s,hY⟩ := h.at_tube P.motion ht (hx.map a)
  have H : Tubes handle M.pts (fun _ : Unit => u ∘ r) :=
    ⟨fun _ => hu.comp hr.toIsEmb,fun _ _ hn => (hn (Subsingleton.elim _ _)).elim⟩
  obtain ⟨B,v,f,hs⟩ := P.surgery.construct M H
  have hB : Surgery M.pts B.pts (u ∘ r) (v ()) f := hs
  obtain ⟨b,hb⟩ := surgery_embedding_iso P.surgery P.extension P.motion a ha
    (hx.reframe hc) hB (w := w) (p := p) s
  exact ⟨B,u ∘ r,v (),f,hx.reframe hc,hB,hY.pullback b hb.1⟩

/-- Lemma 4.3, on representatives of classes modulo sign. -/
theorem PullbackInputs.detects (P : PullbackInputs) (a : Emb M N) (ha : Bijective a.π)
    (ho : Orientable M.pts) {v : HOne M} (h : Detects N (a.hOne v) d) : Detects M v d := by
  obtain ⟨hd,y,χ,hy,hv,hχ,U,p,hp,z,hz,hs⟩ := h
  let e := a.equiv ha
  let x := e.symm y
  have ex : a.π x = y := e.apply_symm_apply y
  have hxy : Signed v (Group.Abelianization.of x) := by
    apply (Signed.map_iff e.abelianizationCongr).mp
    change Signed (a.hOne v) (Group.Abelianization.of (a.π x))
    rwa [ex]
  let : NeZero d := ⟨by omega⟩
  have fi : p.π.range.FiniteIndex := by
    rw [hp]
    exact ⟨by rw [Branched.character_index hχ]; exact NeZero.ne d⟩
  obtain ⟨T,q,b,_,hf,hr⟩ := Cover.pullback_finite_index P.covers a p fi
  have hb := lifted_iso P.covers a ha p q b hf hr
  obtain ⟨t,ht⟩ := hb.2 z
  refine ⟨hd,x,χ.comp a.π,hy.map e.symm,hxy,?_,T,q,?_,t,?_,?_⟩
  · rw [MonoidHom.comp_apply,ex,hχ]
  · rw [hr,hp,MonoidHom.comap_ker]
  · apply ha.1
    change a.π.comp q.π t = a.π (x ^ d)
    rw [← hf,MonoidHom.comp_apply,ht,hz,map_pow,ex]
  · apply CanOperate.pullback P b hb (P.orientCover q ho)
    rwa [ht]

theorem restrict_detects (P : RestrictionInputs) (a : Emb M N) (ha : Bijective a.π)
    (ho : Orientable M.pts) {v : HOne M} (h : Detects N (a.hOne v) d) : Detects M v d :=
  P.pullback.detects a ha ho h

/-- Lemma 4.3 in the set-valued formulation of Definition 4.2. -/
theorem lemma_4_3 (P : PullbackInputs) (a : Emb M N) (ha : Bijective a.π)
    (ho : Orientable M.pts) (v : HOne M) (d : ℕ) :
    (signedClass (a.hOne v),d) ∈ cyclicSurgery N → (signedClass v,d) ∈ cyclicSurgery M := by
  rw [mem_cyclicSurgery, mem_cyclicSurgery]
  exact P.detects a ha ho

end Brunnian
