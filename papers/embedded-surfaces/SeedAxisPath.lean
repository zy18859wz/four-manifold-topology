import TauCeti.GroupTheory.GTree.Axis
/-! Translation length and the actual axis darts for a product of elliptic
elements. The reduced path between their two fixed vertices determines a
fundamental segment. -/
namespace EmbeddedSurfaces.SeedAxisPath
open TauCeti TauCeti.SerreGraph TauCeti.GTree
variable {G : Type*} [Group G] (T : GTree G)

theorem turned_path {x y : G} {a b : T.V} (p : T.Path a b) (hp : Path.IsReduced T.toSerreGraph p)
    (hne : a ≠ b) (xa : x • a = a) (yb : y • b = b)
    (xf : ∀ e ∈ (Path.darts T.toSerreGraph p).head?, x • e ≠ e)
    (yl : ∀ e ∈ (Path.darts T.toSerreGraph p).getLast?, y • e ≠ e) :
    T.translationLength (x*y) = 2 * p.length ∧ T.IsHyperbolic (x*y) ∧
    ∀ e ∈ Path.darts T.toSerreGraph p,
      (T.src e ∈ T.axis (x*y) ∧ T.tgt e ∈ T.axis (x*y)) ∧
      (T.src (x • e) ∈ T.axis (x*y) ∧ T.tgt (x • e) ∈ T.axis (x*y)) := by
  have nonnil : Path.darts T.toSerreGraph p ≠ [] := fun h => hne (Path.eq_of_darts_eq_nil _ p h)
  let list := Path.darts T.toSerreGraph p
  have hf := List.head?_eq_some_head (l := list) nonnil
  have hl := List.getLast?_eq_some_getLast (l := list) nonnil
  have hx : x • b = (x*y) • b := by rw [mul_smul,yb]
  let q : T.Path b ((x*y) • b) := p.reverse.comp ((smulPath x p).cast xa hx)
  have darts : Path.darts T.toSerreGraph q = list.reverse.map T.rev ++ list.map (x • ·) := by
    rw [Path.darts_comp,Path.darts_reverse,Path.darts_cast,darts_smulPath]
  have reduced : Path.IsReduced T.toSerreGraph q := by
    apply (Path.isReduced_comp_iff ..).mpr
    refine ⟨(Path.isReduced_reverse _ _).mpr hp,by rwa [Path.isReduced_cast,isReduced_smulPath],?_⟩
    intro e he f hff
    change e ∈ (Path.darts T.toSerreGraph p.reverse).getLast? at he
    have hf' : (Path.darts T.toSerreGraph p).head? = some (list.head nonnil) := hf
    simp only [Path.darts_reverse,List.getLast?_map,List.getLast?_reverse,hf',
      Option.map_some,Option.mem_some_iff] at he
    simp only [Path.darts_cast,darts_smulPath,List.head?_map,hf',Option.map_some,Option.mem_some_iff] at hff
    subst e; subst f
    rw [T.rev_rev]; exact xf _ hf
  have cyclic : ∀ e ∈ (Path.darts T.toSerreGraph q).getLast?,
      ∀ f ∈ (Path.darts T.toSerreGraph q).head?, (x*y) • f ≠ T.rev e := by
    intro e he f hff
    simp only [darts,List.getLast?_append,List.getLast?_map,hl,Option.map_some,Option.some_or,Option.mem_some_iff] at he
    simp only [darts,List.head?_append,List.head?_map,List.head?_reverse,hl,Option.map_some,Option.some_or,Option.mem_some_iff] at hff
    subst e; subst f
    rw [T.rev_smul,mul_smul,Ne,smul_left_cancel_iff,← T.rev_smul,T.rev_injective.eq_iff]
    exact yl _ hl
  have hb := mem_axis_of_isReduced (T := T) reduced cyclic
  have hlast : (x*y) • b ∈ T.axis (x*y) := (T.smul_mem_axis_iff_of_commute (Commute.refl _)).mpr hb
  refine ⟨(dist_smul_eq_translationLength_of_isReduced (T := T) reduced cyclic).symm.trans
    ((T.isAcyclic.dist_eq_length reduced).trans ?_),isHyperbolic_mul_of_isReduced hp hne xa xf yb yl,?_⟩
  · rw [← Path.length_darts _ q,darts,List.length_append,List.length_map,List.length_reverse,List.length_map,
      show list.length = p.length from Path.length_darts _ p,two_mul]
  · intro e he
    have hr : T.rev e ∈ Path.darts T.toSerreGraph q := by
      rw [darts]; exact List.mem_append_left _ (List.mem_map.mpr ⟨e,List.mem_reverse.mpr he,rfl⟩)
    have ht : x • e ∈ Path.darts T.toSerreGraph q := by
      rw [darts]; exact List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    have c := T.isConvex_axis (x*y)
    exact ⟨⟨by simpa only [tgt_rev] using c.tgt_mem hb hlast reduced hr,
      by simpa only [src_rev] using c.src_mem hb hlast reduced hr⟩,
      c.src_mem hb hlast reduced ht,c.tgt_mem hb hlast reduced ht⟩

end EmbeddedSurfaces.SeedAxisPath
