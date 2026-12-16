module

public import Brunnian.Background.Products
public import Brunnian.Partner.ConnectedCut
public import Brunnian.Units.FixedGluing
public import Brunnian.Units.Meridian

/-!
# Fundamental groups of punctures and connected sums

The same Seifert–van Kampen input is applied to the embedded ball and
then to the first punctured summand. The second map in the resulting
pushout is transported across the given parametrization of the outside.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

/-- Seifert–van Kampen for a collared separating hypersurface, with
coherent basings. The first inclusion and the map into the ambient
manifold have already been based. -/
def CollaredVanKampen : Prop :=
  ∀ {A B X : Four} (a : Emb A X), A.Compact →
    MapsTo a.f A.pts (int4 X.pts) → B.pts = X.pts \ a.f '' int4 A.pts →
    ∀ {D : Body 3} (i : Emb D A), D.pts = bd4 A.pts → i.f = id →
    ∃ (l : Emb D B) (b : Emb B X), l.f = a.f ∧ b.f = id ∧ PiPushout i.π l.π a.π b.π

theorem standard_excision (vk : CollaredVanKampen) : ExcisionInputs :=
  ⟨standard_excision_cut,vk⟩

section Group

variable {A B C D X : Type} [Group A] [Group B] [Group C] [Group D] [Group X]
    {i : D →* A} {l : D →* B} {a : A →* X} {b : B →* X}

theorem PiPushout.trivial_interface (p : PiPushout i l a b) (t : Subsingleton D)
    (e : C ≃* B) :
    PiPushout (1 : Unit →* A) (1 : Unit →* C) a (b.comp e.toMonoidHom) := by
  refine ⟨by simp,?_,?_⟩
  · intro G _ f g _
    obtain ⟨j,hf,hg⟩ := p.lift f (g.comp e.symm.toMonoidHom)
      (fun z => by rw [t.elim z 1]; simp)
    exact ⟨j,hf,fun y => by simpa using hg (e y)⟩
  · intro G _ f g h k
    exact p.unique f g h (fun y => by simpa using k (e.symm y))

end Group

theorem simply_connected_boundary (h₃ : SimplyConnectedSpace ↥(sphere 3)) {A : Region}
    (d : Diffeomorphic (sphere 3) A) :
    ∃ C : Body 3, C.pts = A ∧ Subsingleton C.π := by
  obtain ⟨S,hS,_⟩ := sphere_body (n := 3) (by decide) (by decide)
  let _ : SimplyConnectedSpace S.pts := by rw [hS]; exact h₃
  have t : Subsingleton S.π := inferInstanceAs (Subsingleton (FundamentalGroup S.pts S.base))
  obtain ⟨f,hf⟩ := d
  have u : IsDiff f S.pts A := by rw [hS]; exact hf
  obtain ⟨C,hC⟩ := Partner.model_image u
  have e : IsDiff f S.pts C.pts := by rw [hC]; exact u
  let k := Emb.ofMap S C e.toIsEmb
  exact ⟨C,hC,(k.bijective e).2.subsingleton⟩

theorem puncture_inclusion (h₃ : SimplyConnectedSpace ↥(sphere 3)) (p : ExcisionInputs)
    {X : Four} {f : V → V} (b : IsEmb f (disk 4) (int4 X.pts)) :
    ∃ (A : Four) (j : Emb A X), A.pts = punctured X.pts f ∧ j.f = id ∧ Bijective j.π := by
  obtain ⟨B,hB,t⟩ := standard_ball_group (n := 4) (by decide) (by decide)
  have d : Diffeomorphic (sphere 3) (bd4 B.pts) := by
    rw [hB,standard_shapes.diskFace]
  obtain ⟨C,hC,c⟩ := simply_connected_boundary h₃ d
  let i := Emb.incl C B (hC.le.trans edge_subset)
  have h : IsEmb f B.pts (int4 X.pts) := by rw [hB]; exact b
  let a := Emb.ofMap B X (Partner.emb_region h)
  have cb : B.Compact := by rw [Body.Compact,hB]; exact standard_shapes.diskCpt
  obtain ⟨A,hA,_⟩ := p.cut a cb h.maps (hC ▸ C.isConnected)
  obtain ⟨_,j,_,hj,po⟩ := p.vanKampen a cb h.maps hA i hC rfl
  have bi : Bijective i.π :=
    ⟨fun _ _ _ => c.elim _ _,fun y => ⟨1,t.elim _ _⟩⟩
  refine ⟨A,j,?_,hj,po.right_bijective bi⟩
  rw [hA,hB]
  rfl

theorem standard_sum_groups (h₃ : SimplyConnectedSpace ↥(sphere 3)) (p : ExcisionInputs) :
    Basis.SumGroups := by
  rintro P Z X cp _ cx _ _ rfl rfl D
  obtain ⟨A,i,hA,hi,bi⟩ := puncture_inclusion h₃ p D.first
  obtain ⟨B,j,hB,hj,bj⟩ := puncture_inclusion h₃ p D.second
  have d : IsEmb D.left A.pts X.pts := by rw [hA]; exact D.inl
  let a := Emb.ofMap A X d
  have ha : MapsTo a.f A.pts (int4 X.pts) := by
    rw [show int4 X.pts = X.pts from Body.int_eq_of_closed cx]
    exact d.maps
  obtain ⟨_,compact,face⟩ := FixedGluing.puncture_facts standard_round_inputs cp D.first
  rw [← hA] at compact face
  have m : Diffeomorphic (sphere 3) (bd4 A.pts) := by
    rw [face]
    exact ⟨_,D.first.onto_image.restrict_image (sphere_disk_subset 3)⟩
  obtain ⟨C,hC,t⟩ := simply_connected_boundary h₃ m
  let u := Emb.incl C A (hC.le.trans edge_subset)
  obtain ⟨R,hR,_⟩ := p.cut a compact ha (hC ▸ C.isConnected)
  obtain ⟨_,k,_,hk,q⟩ := p.vanKampen a compact ha hR u hC rfl
  have rd : IsDiff D.right B.pts R.pts := by
    change R.pts = X.pts \ D.left '' int4 A.pts at hR
    rw [hB,hR,hA]
    exact FixedGluing.outside standard_round_inputs cp D
  let l := Emb.ofMap B R rd.toIsEmb
  refine ⟨A,B,i,j,a,k.comp l,hA,hB,hi,hj,bi,bj,rfl,?_,
    q.trivial_interface t (l.equiv (l.bijective rd))⟩
  change k.f ∘ D.right = _
  rw [hk,id_comp]

end Brunnian
