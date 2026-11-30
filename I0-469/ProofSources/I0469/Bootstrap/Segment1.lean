module
public import I0469.Bootstrap.Checkpoints
public import I0469.BootLoader

@[expose] public section
namespace PalomarI0469

set_option maxRecDepth 10000
set_option maxHeartbeats 64000000

def loaderCut : Packed := (3, 0x48888, 0x55555555555555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab)

private def checkpoints : List Checkpoint := [
  (2000, (1, 0x488889911111111111, 0x15555aab)),
  (2000, (2, 0x48888e44444444c8888888888888, 0x1555555)),
  (2000, (1, 0x244444422222226444444444444444444522222222, 0x555)),
  (2000, (0, 0x24444442222222c8888888888, 0x15555555555555555555555aaaab)),
  (2000, (4, 0x24444464444445222222222222291111111111, 0x5555555555555555554)),
  (2000, (1, 0x9111119111119111111111191111111111111, 0xaaaaaaaaaaaaaaaaaaaaaab)),
  (2000, (4, 0x9111119111132222222222911111111111111, 0x555555555555555555555555554)),
  (2000, (1, 0x911111911116444444, 0x55555555555555555555555555555555555555555555556aa)),
  (2000, (4, 0x91111191111644444591111111111, 0x55555555555555555555555555555555555555554)),
  (2000, (1, 0x91111191111c8889911111111111111111111111111111111111, 0xaaaaaaaaaaaaaaaaaaab)),
  (2000, (1, 0x244444c8888a44452222222222222222222222222222222222222222222222222222222, 0x5555)),
  (2000, (2, 0x911113222229164444444444444444444444444444444444444444444, 0x155555555555555555554)),
  (2000, (0, 0x244444c888c8c888888888888888888888888888888888888888888888888888888, 0xaaaaaaaaaaaab)),
  (2000, (4, 0x91111322233911111111111111111111111111111111111111111111111111111111110, 0xaaaaaaaaaa)),
  (2000, (1, 0x91111323222222222222222222222222, 0x1555555555555555555555555555555555555555555555555555)),
  (2000, (1, 0x244444c8, 0xaaaaaaaaaad555555555555555555555555555555555555555555555555555555555555555555555554)),
  (2000, (0, 0x91111339111111111111111111111111111111111111111111111111111111111111111111111488888888, 0x155555556)),
  (2000, (1, 0x9111165222222222222222222222222222222222222222222222222222222222222222222322, 0x55555555555555555555555)),
  (2000, (0, 0x2444451111111111111111111111111111111111111111111111111111111111111111111488888888888888888888888, 0xaaaaab)),
  (1733, (3, 0x48888, 0x55555555555555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab))
]

theorem sharedLoaderPrefix : packedRun loaderPrefix 39733 start =
    some loaderCut := by
  have checked : ReplayChain loaderPrefix start checkpoints := by
    unfold checkpoints
    repeat first
      | apply ReplayChain.next
      | exact ReplayChain.done _
      | as_aux_lemma => decide +kernel
  have result := checked.run
  exact result

theorem startupSegment1 : packedRun machine 39753 start = some loaderExit := by
  have run := join (loader_prefix_literal sharedLoaderPrefix)
    (show packedRun machine 20 loaderCut = some loaderExit by decide +kernel)
  exact run

theorem unmerged_loader : packedRun unmerged 39753 start = some loaderExit := by
  have run := join (loader_prefix_unmerged sharedLoaderPrefix)
    (show packedRun unmerged 20 loaderCut = some loaderExit by decide +kernel)
  exact run

theorem canonical_loader : packedRun Decoder.canonicalMachine 39769 start = some loaderExit := by
  have run := join (loader_prefix_canonical sharedLoaderPrefix)
    (show packedRun Decoder.canonicalMachine 36 loaderCut =
      some loaderExit by decide +kernel)
  exact run


end PalomarI0469
