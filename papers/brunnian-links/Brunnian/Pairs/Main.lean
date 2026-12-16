module

public import Brunnian.Pairs.Join
public import Brunnian.Partner.Smoothing

/-!
# Pasting diffeomorphisms of pairs at a transverse cut

The local collar input refers to a single marked manifold. Here the
cutting equation and the two specified embeddings verify its hypotheses,
and the resulting diffeomorphism has the prescribed pointwise values.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Partner KnotUnits

theorem standard_pair_paste (c : SupportedPairGerm) : PairPaste := by
  intro P Q A T J K a b g cp cq ma ca cut ha hb hg e j k sa sb sg
  have da : IsEmb a A (int4 P.pts) := by rw [int4,Body.int_eq_of_closed cp]; exact ha
  have db : IsEmb b A (int4 Q.pts) := by rw [int4,Body.int_eq_of_closed cq]; exact hb
  obtain ⟨f,hf,q⟩ := match_coordinates da db
  have face : f '' (a '' bd4 A) = b '' bd4 A := by
    rw [← image_comp]
    exact image_congr (q.mono edge_subset)
  have ag : EqOn f g (a '' bd4 A) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (q hx.1).trans (e hx).symm
  have sub : T ⊆ A := by
    obtain ⟨_,_,_,_,n,_,_,rfl,rfl⟩ := cut
    exact sdiff_subset_sdiff_left n.subset
  have l : f '' (J ∩ a '' A) = K ∩ b '' A := by
    rw [← sa,← sb,← image_comp,image_congr (q.mono sub)]
  have r : g '' (J ∩ (P.pts \ a '' int4 A)) = K ∩ (Q.pts \ b '' int4 A) := by
    have split {W V' Z : Region} (h : W ⊆ V') : W ∩ (V' \ Z) = W \ Z :=
      Set.ext fun _ => ⟨fun u => ⟨u.1,u.2.2⟩,fun u => ⟨u.1,h u.1,u.2⟩⟩
    rw [split j.subset,split k.subset]
    exact sg
  obtain ⟨p,d,h,core⟩ := Pairs.glue c (Decomposition.of_emb P.manifold ma ca da)
    (Decomposition.of_emb Q.manifold ma ca db)
    (by rw [← show a '' int4 A = int4 (a '' A) from ha.onto_image.image_inside 4])
    j k (fun _ hx => Pairs.transverse_cut cut ma cp ha j sa hx) hf hg face ag l r
  exact ⟨p,d,fun _ hx => (h (mem_image_of_mem a hx)).trans (q hx),core⟩

end Brunnian
