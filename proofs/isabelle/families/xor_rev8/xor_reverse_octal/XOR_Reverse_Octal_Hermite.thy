theory XOR_Reverse_Octal_Hermite
  imports XOR_Reverse_Octal "Shared_Carry_Dynamics.Ordered_Hermite_Word"
begin

text \<open>The admitted source has already supplied the two aligned operands
and the multiplication inlet. The Hermite projection follows the physical
digit order and appends out-of-width zeroes only to the selected readout.\<close>

lemma xor_oct_hermite_carry_join:
  assumes "xor_oct_block m a c = (mid, lo)" "xor_oct_block m b mid = (out, hi)"
  shows "xor_oct_block m (a @ b) c = (out, lo @ hi)"
    and "ordered_word_hermite (map int (snd (xor_oct_block m (a @ b) c))) =
      word_jet_add (ordered_word_hermite (map int lo))
        (word_jet_mul (word_jet_shift (length lo)) (ordered_word_hermite (map int hi)))"
  using assms by (simp_all add: xor_oct_block_append ordered_word_hermite_append)

lemma xor_oct_hermite_physical_clip:
  fixes raw :: "nat list"
    and start count :: nat
  defines "clip \<equiv> take count (drop start (xor_oct_trim raw))"
  shows "ordered_word_hermite (map int (clip @ replicate padding 0)) =
    ordered_word_hermite (map int clip)"
  by (simp add: map_replicate ordered_word_hermite_padding)

ML \<open>
  val checked = @{thms xor_oct_hermite_carry_join xor_oct_hermite_physical_clip};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Octal Hermite refinement is unchecked";
\<close>

end
