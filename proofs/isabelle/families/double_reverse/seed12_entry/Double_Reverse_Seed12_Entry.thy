theory Double_Reverse_Seed12_Entry
  imports Double_Reverse_Rail_Width_Transfer.Double_Reverse_Rail_Width_Transfer
    Double_Reverse_Rail_Strip.Double_Reverse_Rail_Strip
begin

lemma seed12_initial:
  "list_all (\<lambda>b. b < 1000) [21::nat] \<and>
    reflected_pad_equiv (decode_b3_list [21]) [1,2]"
proof -
  have padding: "reflected_pad_equiv ([1,2] @ [0]) [1,2]"
    by (rule reflected_pad_equiv.high) simp
  show ?thesis using padding by (simp add: decode_b3_list_def decode_b3_def)
qed

lemma seed12_stripped:
  "reflected_strip (rev ((reflected_physical_word 2 ^^ (2*k)) [2,1])) =
    reflected_strip (decode_b3_list (chunk_pairs [21] k))"
proof -
  have d: "reflected_decimal [2::nat,1]" by simp
  have wave: "reflected_pad_equiv (reflected_me_word 2 (2*k) [1,2])
      (rev ((reflected_physical_word 2 ^^ (2*k)) [2,1]))"
    using reflected_wave_padding_equiv[where m=2 and t="2*k", OF _ d] by simp
  have chunks: "reflected_pad_equiv (decode_b3_list (chunk_pairs [21] k))
      (reflected_me_word 2 (2*k) [1,2])"
    using chunk_pairs_sound[where k=k, OF seed12_initial[THEN conjunct1] seed12_initial[THEN conjunct2]] by simp
  show ?thesis using reflected_pad_equiv_strip[OF reflected_pad_equiv.compose[OF chunks wave]] by simp
qed

lemma seed12_width_1576:
  "length ((reflected_physical_word 2 ^^ 1576) [2,1]) = 790"
  using seed12_width_transfer[of 1563] seed97_width_four_phase(4)[of 390] by simp

local_setup \<open>Chunk_Entry.run [21] 788 "seed12_788" []\<close>

ML \<open>
  val checked = @{thms seed12_initial
    seed12_stripped
    seed12_width_1576};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted rail facts";
\<close>
end
