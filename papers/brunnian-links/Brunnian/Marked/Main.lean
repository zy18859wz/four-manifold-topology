module

public import Brunnian.Marked.Substitution
public import Brunnian.Marked.Triple

/-!
# Finite marked products in Section 2

* `Marked.construct` fills any finite collection of affine product holes.
* `Marked.permutation` and `Marked.independence` keep the markings and
  the entire exterior boundary pointwise in the specified coordinates.
* `Marked.Diagram.standardize` prescribes the outer map to a handle.
* `Marked.substitution`, `Marked.Diagram.substitute_one` and
  `Marked.associative` keep the innermost marked embeddings.
* `Marked.binary_iff` identifies the two-hole specialization with
  `PairProduct` from Lemma 2.3.
-/
