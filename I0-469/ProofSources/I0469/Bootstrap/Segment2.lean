module
public import I0469.Bootstrap.Checkpoints

@[expose] public section
namespace PalomarI0469

set_option maxRecDepth 10000
set_option maxHeartbeats 64000000

private def checkpoints : List Checkpoint := [
  (247, (69, 0x84000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab555555555)),
  (2000, (37, 0x8d000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad5555555, 0x54aaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (70, 0x8f40, 0x554aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5555555555555555555555555555555555555555555555555555555555555555550)),
  (2000, (69, 0x8fe80aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x5554aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab)),
  (2000, (72, 0x23ff0155555555555555555555555555555555555555555555, 0x15555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (69, 0xb10002aaaaaaaa, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad555555555555555555555555555555555555555555555555555555555)),
  (2000, (51, 0x2d4000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad555555555, 0x6aaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (52, 0xb74002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x352aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad55555555)),
  (2000, (69, 0xb7e802, 0x3552aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad55555555555555555555555555555555555555555555555555555555555555555)),
  (2000, (51, 0xb7fa02aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55555555555, 0x35552aaaaaaaaaaaaaaaaaaa)),
  (2000, (37, 0x304000555555555555555555555555555555555555555555555, 0x195555555555555555555555555555555556aaaaaaaaaaaaaaaaaaaaa)),
  (2000, (51, 0x30e80055555555, 0x1a9555555555555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (69, 0x30fa005555555555555555555555555555555555555555555555555555555555555555556aaaaaaaaaaaaa, 0x1aa9555555555555555555)),
  (2000, (37, 0xc3fa01555555555555555555555555555555555555555, 0x6aaa9555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (69, 0x3240002aaaaaaaaaaaaaaaaaaaaaaaaaa, 0x1aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad555555555555555555555555555555555555555)),
  (2000, (51, 0xcb4000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad555555555555555555555555, 0xd2aaaaaaaa)),
  (2000, (52, 0xcbd000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xd54aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5555555555555555555555555555)),
  (2000, (69, 0xcbfa00aaaaaaaaaaaaaaaaaaaaa, 0xd554aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab555555555555555555555555555555555555555555555)),
  (2000, (69, 0x3480001555555555555555555555555555555555555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x35)),
  (2000, (37, 0x35a00015555555555555555555555555555555555555, 0x6a555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (51, 0x35f40015555555555555555, 0x6aa55555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (91, 0x35fe000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad55555555555555555555555, 0x6aaa5555555)),
  (2000, (52, 0xe140002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x34aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad55555555555555555555555)),
  (2000, (69, 0xe1e8002aaaaaaa, 0x354aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad5555555555555555555555555555555555555555555555555555555555)),
  (2000, (51, 0xe1fa002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab555555555555, 0x3554aaaaaaaaaaaaaaaaaaa)),
  (2000, (52, 0xe1fe802aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x355552aaaaaaaaaaaaaaaaaaaaaaaaaaaaad5555555555555555555555555)),
  (2000, (51, 0x3950000555555555555, 0x195555555555555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (69, 0x39740005555555555555555555555555555555555555555555555555555555555555555556aaaaaaaaa, 0x1a955555555555555555555555)),
  (2000, (37, 0xe5f400155555555555555555555555555555555555555555555555555555, 0x6aa95555555555555555555555555555555aaaaaaaaaaaaa)),
  (2000, (71, 0xe5ff000aaa, 0x6aaa9555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (51, 0x3aa00002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5555, 0x32aaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (52, 0x3ae80002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x354aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad)),
  (2000, (70, 0x3afa, 0x3554aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad555555555555555555555555555555555555555555555555555555555555555554000)),
  (2000, (51, 0xf1000005555555555555555555555555555555555555555555555555555555555, 0xd5555555555555555555555555555555556aaaaaaaa)),
  (2000, (52, 0xf3400005555555555555555555555555555555555555555555555555555555555555555556aaaaaaaaaaaaaaaa, 0x1a95555555555555555)),
  (2000, (92, 0x3cf80000aaaaaaaaaaaaaaaaa, 0x6aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5555555555555555555555555555555555555555555555555)),
  (2000, (69, 0xf8340002aaaaaaaaaaaaaaaaaaaaaa, 0x34aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad5555555555555555555555555555555555555555555)),
  (2000, (69, 0x3e2100005555555555555555555555555555555555555555555555555555555555555555556aaaaaaaaaaaaaaaaaa, 0xd555555555555555)),
  (2000, (37, 0x3e2340005555555555555555555555555555555555555555555555555555555555, 0x1a9555555555555555555555555555555556aaaaaaaa)),
  (2000, (42, 0x3e, 0x1aa955555555555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0007c4)),
  (2000, (71, 0x3e23fc002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x1aaa95555555555555555555555555555556aaaaaaaaaaa)),
  (2000, (37, 0xf8aa0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad55555555555555555, 0xd2aaaaaaaaaaaaaaa)),
  (2000, (37, 0x3e3200001555555555555555555555555555, 0x65555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (51, 0x3e37400015555555555, 0x6a555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (69, 0x3e37d0001555555555555555555555555555555555555555555555555555555555555555555aaaaaa, 0x6aa55555555555555555555555555)),
  (2000, (37, 0xf8dfd000555555555555555555555555555555555555555555555555555555555, 0x1aaaa5555555555555555555555555555556aaaaaaaaa)),
  (2000, (70, 0x3e44, 0xcaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55555555555555555555555555555555555555555555555555555555555555555500000)),
  (2000, (69, 0x3e4e80000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xd4aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5555555555555555555555555)),
  (2000, (92, 0xf93f00001555555555555555555555555555555555555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x355555)),
  (2000, (37, 0x3e6a00000555555555555555555555555555555555555555555, 0x1a5555555555555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (63, 0x3e6f, 0x1aa555555555555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000)),
  (2000, (51, 0x3e6fd0000555555555555555555555555555555555555555555555555555555555, 0x1aaa55555555555555555555555555555556aaaaaaaaa)),
  (2000, (37, 0x3e84000002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55555555555555, 0x32aaaaaaaaaaaaaaaaaaa)),
  (2000, (52, 0x3e8d000002aaaaaaaaaaaaaaaaaaaaaaaaa, 0x352aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad5555555555555555555555555555555555555555)),
  (2000, (51, 0xfaa800000555555, 0x195555555555555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (51, 0xfaba00000555555555555555555555555555555555555555555555555555555555555, 0x1a9555555555555555555555555555555556aaaaaa)),
  (2000, (52, 0x3eafa00001555555555555555555555555555555555555555555555555555555555555555555aaaaaaaaaaaaa, 0x6aa9555555555555555555)),
  (2000, (37, 0x3eafe80001555555555555555, 0x6aaa9555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (69, 0xfb14000002aaaaaaaaaaaaaaaaaaa, 0x32aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad5555555555555555555555555555555555555555555555)),
  (2000, (51, 0xfb1d000002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab555555, 0x352aaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (37, 0xfb1f400002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5, 0x3554aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (72, 0x3ec7f8000055555, 0xd5555555555555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (71, 0xfb5c000000aaaaaaaaaaaaaaaaaaaaa, 0x69555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)),
  (2000, (51, 0x3eea0000002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5555, 0x32aaaaaaaaaaaaaaaaaaaaaaaaaaaaa))
]

theorem startupSegment2 : packedRun machine 126247 loaderExit =
    some boundary2 := by
  have checked : ReplayChain machine loaderExit checkpoints := by
    unfold checkpoints
    repeat first
      | apply ReplayChain.next
      | exact ReplayChain.done _
      | as_aux_lemma => decide +kernel
  have result := checked.run
  exact result

end PalomarI0469
