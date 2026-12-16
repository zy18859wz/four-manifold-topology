module

public import Brunnian.Bouquet.GraphGlue
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Moving the endpoints of attached intervals

An edge in the first space is sent to its counterpart in the second,
preceded and followed by the chosen endpoint paths in the base. The
two composites merely add pairs of opposite paths. Contract those
pairs keeping all endpoints fixed, then glue the homotopies along X.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet.Graph
open Set Function unitInterval ContinuousMap

variable {ι X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def route {x y s t : Y} (a : Path x s) (b : Path y t) (p : Path s t) : Path x y :=
  (a.trans p).trans b.symm

theorem cancel {x y s t : Y} (a : Path x s) (b : Path y t) (p : Path x y) :
    (route a b (route a.symm b.symm p)).Homotopic p := by
  open Path.Homotopic in
    have c := ((trans_assoc a a.symm p).symm.trans
      ((trans_symm a).hcomp (Path.Homotopic.refl p))).trans (refl_trans p)
    have e := (trans_assoc a (a.symm.trans p) b).symm.trans (c.hcomp (Path.Homotopic.refl b))
    rw [route,route,Path.symm_symm]
    exact (e.hcomp (Path.Homotopic.refl b.symm)).trans ((trans_assoc p b b.symm).trans
      (((Path.Homotopic.refl p).hcomp (trans_symm b)).trans (trans_refl p)))

theorem join_action (f : Z → Y) {x y z : Z} {u v w : Y}
    {p : Path x y} {q : Path y z} {r : Path u v} {s : Path v w}
    (h : ∀ t, f (p t) = r t) (k : ∀ t, f (q t) = s t) (t : I) :
    f ((p.trans q) t) = (r.trans s) t := by
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · exact h _
  · exact k _

variable (G : Graph ι X Y) (H : Graph ι X Z)

def along {x y : X} (p : Path x y) := p.map G.incl.continuous

theorem along_symm {x y : X} (p : Path x y) : G.along p.symm = (G.along p).symm :=
  (Path.map_symm p _).symm

def moves (a : ∀ i, Path (G.src i) (H.src i)) (b : ∀ i, Path (G.dst i) (H.dst i))
    (f : C(Y,Z)) : Prop :=
  (∀ x, f (G.incl x) = H.incl x) ∧
  ∀ i t, f (G.arc i t) = route (H.along (a i)) (H.along (b i)) (H.line i) t

variable [Finite ι] [CompactSpace X] [T2Space Y]

theorem move (a : ∀ i, Path (G.src i) (H.src i)) (b : ∀ i, Path (G.dst i) (H.dst i)) :
    ∃ f : C(Y,Z), G.moves H a b f :=
  G.extend H.incl fun i => route (H.along (a i)) (H.along (b i)) (H.line i)

theorem roundtrip {a : ∀ i, Path (G.src i) (H.src i)}
    {b : ∀ i, Path (G.dst i) (H.dst i)} {f : C(Y,Z)} {g : C(Z,Y)}
    (u : G.moves H a b f) (v : H.moves G (fun i => (a i).symm) (fun i => (b i).symm) g) :
    (g.comp f).Homotopic (ContinuousMap.id Y) := by
  let p (i : ι) := route (G.along (a i)) (G.along (b i))
    (route (G.along (a i).symm) (G.along (b i).symm) (G.line i))
  refine G.homotopy _ (fun x => (congrArg g (u.1 x)).trans (v.1 x)) p ?_ ?_
  · intro i t
    rw [ContinuousMap.comp_apply,u.2 i t]
    unfold p route
    apply join_action
    · apply join_action
      · exact fun _ => v.1 _
      · exact v.2 i
    · exact fun _ => v.1 _
  · intro i
    dsimp only [p]
    rw [along_symm,along_symm]
    exact cancel _ _ _

variable [T2Space Z]

theorem shift (a : ∀ i, Path (G.src i) (H.src i)) (b : ∀ i, Path (G.dst i) (H.dst i)) :
    ∃ e : Y ≃ₕ Z, (∀ x, e (G.incl x) = H.incl x) ∧
      ∀ x, e.invFun (H.incl x) = G.incl x := by
  obtain ⟨f,u⟩ := G.move H a b
  obtain ⟨g,v⟩ := H.move G (fun i => (a i).symm) (fun i => (b i).symm)
  have t : (f.comp g).Homotopic (ContinuousMap.id Z) := by
    apply H.roundtrip G v
    simpa only [Path.symm_symm] using u
  exact ⟨⟨f,g,G.roundtrip H u v,t⟩,u.1,v.1⟩

end Brunnian.Bouquet.Graph
