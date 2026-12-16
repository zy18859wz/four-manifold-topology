module

public import Brunnian.Geometry.Homotopy
public import Brunnian.Geometry.Excision

/-!
# Van Kampen with a fold onto one side

An inclusion of the separating hypersurface onto the first side need
only be surjective on fundamental groups when a compatible fold to the
other side exists. We track the possible change of basing explicitly.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function CategoryTheory ContinuousMap

/-- Van Kampen on a manifold split along a closed embedded hypersurface.
There is no compactness assumption. The pieces are relatively closed and
their common boundary is bicollared. -/
def SplitVanKampen : Prop :=
  ∀ {A B X : Four} {D : Body 3}, bd4 X.pts = ∅ →
    A.pts ∪ B.pts = X.pts → A.pts ∩ B.pts = D.pts →
    bd4 A.pts = D.pts → bd4 B.pts = D.pts →
    (∃ F : Region, IsClosed F ∧ A.pts = X.pts ∩ F) →
    (∃ G : Region, IsClosed G ∧ B.pts = X.pts ∩ G) →
    ∃ (i : Emb D A) (l : Emb D B) (a : Emb A X) (b : Emb B X),
      i.f = id ∧ l.f = id ∧ a.f = id ∧ b.f = id ∧ PiPushout i.π l.π a.π b.π

section Group
variable {D A B X : Type} [Group D] [Group A] [Group B] [Group X]

theorem iso_of_fold {i : D →* A} {l : D →* B} {a : A →* X} {b : B →* X}
    (P : PiPushout i l a b) (hi : Surjective i)
    (r : A →* B) (hr : ∀ d, r (i d) = l d) : Bijective b := by
  obtain ⟨s,ha,hb⟩ := P.lift r (MonoidHom.id B) hr
  have br : b.comp s = MonoidHom.id X := by
    apply P.unique
    · intro y
      obtain ⟨d,rfl⟩ := hi y
      change b (s (a (i d))) = a (i d)
      rw [ha, hr, P.comm]
    · intro y
      exact congrArg b (hb y)
  exact ⟨(show LeftInverse s b from hb).injective,
    (show RightInverse s b from fun x => DFunLike.congr_fun br x).surjective⟩

end Group

variable {A B X : Four} {D : Body 3} {f k : V → V}

/-- Surjectivity of the boundary inclusion follows if the identity of
the piece can be homotoped to a map with image in the boundary. -/
theorem boundary_surj (i : Emb D A) (hi : i.f = id)
    (hk : ContinuousOn k A.pts) (hm : MapsTo k A.pts D.pts)
    (ht : ∀ F : C(A.pts, A.pts), (∀ x : A.pts, (F x).val = k x.val) →
      F.Homotopic (ContinuousMap.id _)) : Surjective i.π := by
  obtain ⟨q, hq⟩ := Induces.exists_of_continuous A D hk hm
  have h : Induces A A k (i.π.comp q) := by
    have h' := i.induced.comp hq
    rwa [hi, id_comp] at h'
  obtain ⟨F, he, hf⟩ := h
  have e := asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso (ht F he).some)
  have h' : Induces A A id (i.π.comp q) :=
    ⟨ContinuousMap.id _, fun _ => rfl, hf.transport e⟩
  have hb := h'.bijective_of_diff (IsDiff.id _)
  exact fun y => by
    obtain ⟨x,hx⟩ := hb.2 y
    exact ⟨q x,hx⟩

theorem fold_pushout {i : Emb D A} {l : Emb D B} {a : Emb A X} {b : Emb B X}
    (hi : i.f = id) (hl : l.f = id) (P : PiPushout i.π l.π a.π b.π)
    (hs : Surjective i.π) (hf : IsEmb f A.pts B.pts) (he : EqOn f id D.pts) :
    Bijective b.π := by
  let j := Emb.ofMap A B hf
  have eq : EqOn (j.comp i).f l.f D.pts := by
    change EqOn (f ∘ i.f) l.f D.pts
    rw [hi, hl, comp_id]
    exact he
  obtain ⟨u,hu⟩ := ((j.comp i).induced.congr eq).conjugate l.induced
  exact iso_of_fold P hs ((MulAut.conj u).toMonoidHom.comp j.π) (fun d => (hu d).symm)

end Brunnian.Relative

