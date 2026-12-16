module

public import Brunnian.Association.Applications

/-!
# Marked circle systems transported through the summing sphere

The puncturing ball stays off every closed solid tube. The inclusion of
the punctured first summand into a sum with a simply connected second
summand is an isomorphism on fundamental groups. Keeping both inclusions
explicit accounts for the basings in the transported free basis.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Association
open Set Function KnotUnits Brunnian.Basis

variable {ι : Type} {J N X : Four}

/-- A family and a summing ball disjoint from all of it. -/
structure MarkedSide (J N X : Four) (ι : Type) where
  d : SumDiagram J.pts N.pts X.pts
  W : Family J ι
  off : ∀ j, Disjoint (d.leftBall '' disk 4) (W.u j '' handle)

namespace MarkedSide
variable (T : MarkedSide J N X ι)

def tubes (j : ι) := T.d.left ∘ T.W.u j

theorem through (j : ι) : MapsTo (T.W.u j) handle (punctured J.pts T.d.leftBall) :=
  avoids (into_region (T.W.tubes.emb j)) (T.off j)

theorem system (cx : X.Closed) : Tubes handle X.pts T.tubes := by
  constructor
  · intro j
    rw [closed_int cx]
    exact T.d.inl.comp ((T.W.tubes.emb j).restrict Subset.rfl (T.through j))
  · intro i j ne
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact disjoint_left.mp (T.W.tubes.disjoint ne) ⟨x,hx,rfl⟩
      ⟨y,hy,T.d.inl.inj (T.through j hy) (T.through i hx) e⟩

theorem basis (p : SumGroups) (cn : N.Closed) (sc : Subsingleton N.π)
    (cj : J.Closed) (cx : X.Closed) :
    ∃ b : FreeGroup ι ≃* X.π, ∀ j, Represents X (T.tubes j) (b (FreeGroup.of j)) := by
  obtain ⟨A,B,l,k,_,q,_,hB,_,hk,bl,bk,_,hq,s⟩ :=
    p N J X cn cj cx rfl rfl (FixedGluing.swap T.d)
  have t : Subsingleton A.π := ⟨fun x y => bl.1 (sc.elim (l.π x) (l.π y))⟩
  have z := s.right_bijective ⟨fun _ _ _ => Subsingleton.elim _ _,fun y => ⟨(),t.elim _ _⟩⟩
  refine ⟨(T.W.b.trans (k.equiv bk).symm).trans (q.equiv z),fun j => ?_⟩
  have h : MapsTo (T.W.u j) (sphere 1) B.pts := by
    rw [hB]
    exact (T.through j).mono_left core_subset
  have a := (through_puncture k hk bk (T.W.rep j) h).map q
  rw [hq] at a
  exact a

variable [Finite ι]

theorem choose_side (H : PositionInputs) (cj : J.Closed)
    (d : SumDiagram J.pts N.pts X.pts) (W : Family J ι) :
    Nonempty (MarkedSide J N X ι) := by
  obtain ⟨f,hf,off⟩ := H.moveBall cj W.tubes d.first
  obtain ⟨e,he,_⟩ := move_balls d hf (IsDiff.id _)
  exact ⟨⟨e,W,fun j => by rw [he]; exact off j⟩⟩

include T in
theorem align (H : PositionInputs) (cn : N.Closed) (sc : Subsingleton N.π)
    (cj : J.Closed) (cx : X.Closed) {s : ℕ} (w : WithHandles s N.pts X.pts)
    (U : Family X ι) :
    ∃ L : MarkedSide J N X ι, ∀ i, EqOn (L.tubes i) (U.u i) handle := by
  have hc := rank H sc cx w U.b
  obtain ⟨c,rep⟩ := T.basis H.sums cn sc cj cx
  have h : ∃ f, IsDiff f X.pts X.pts ∧
      ∀ i, Represents X (f ∘ T.tubes i) (U.b (FreeGroup.of i)) := by
    by_cases hs : 0 < s
    · let α := c.symm.trans U.b
      obtain ⟨f,hf,ind⟩ := H.realize cn sc cx w hs α
      let a : Emb X X := ⟨f,α.toMonoidHom,hf.toIsEmb,ind⟩
      refine ⟨f,hf,fun i => ?_⟩
      have m := (rep i).map a
      change Represents X (f ∘ T.tubes i) (U.b (c.symm (c (FreeGroup.of i)))) at m
      rwa [c.symm_apply_apply] at m
    · have q : IsEmpty ι := by
        by_contra! hn
        exact hs (hc ▸ Nat.card_pos)
      exact ⟨id,.id _,fun i => isEmptyElim i⟩
  obtain ⟨f,hf,hrep⟩ := h
  obtain ⟨g,hg,e⟩ := H.moveTubes ((T.system cx).post hf) U.tubes
    (fun i => ⟨_,hrep i,U.rep i⟩)
  let d := T.d.post (hg.comp hf)
  have he (i : ι) : ∃ a : Reframe, EqOn (U.u i) ((d.left ∘ T.W.u i) ∘ a.r) handle := by
    have m := (hg.toIsEmb.comp hf.toIsEmb).comp ((T.system cx).emb i |>.restrict Subset.rfl
      ((T.system cx).maps i))
    apply coordinates (U.tubes.emb i) m
    · simpa only [image_comp] using (e i).1.symm
    · simpa only [image_comp] using (e i).2.symm
  choose a ha using he
  refine ⟨⟨d,T.W.reframe a,?_⟩,fun i => (ha i).symm⟩
  intro j
  change Disjoint (T.d.leftBall '' disk 4) ((T.W.u j ∘ (a j).r) '' handle)
  rw [image_comp,(a j).solid.image]
  exact T.off j

end MarkedSide
end Brunnian.Association
