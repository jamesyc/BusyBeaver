module
public import I0469.ReplayChain

@[expose] public section
namespace PalomarI0469

/-- Boundary tape words, with the cell nearest the head in the least significant bit. -/
def start : Packed := (0, 0x0, 0x0)
def loaderExit : Packed := (7, 0x1, 0x15555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa80000)
def boundary2 : Packed := (51, 0x3eea0000002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5555, 0x32aaaaaaaaaaaaaaaaaaaaaaaaaaaaa)
def boundary3 : Packed := (37, 0x629a00000000002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5555, 0xea556aaaaaaaaaaaaaaaaaaaaaaaaaa)
def boundary4 : Packed := (37, 0x7ace800000000000002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5, 0x754aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)
def boundary5 : Packed := (37, 0xc5be800000000000000005555555555555555555555, 0x1eaa96d555555555555555555555555555556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)
def boundary6 : Packed := (73, 0xe2dff0000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad555555555555555555555555555555, 0x3d555)
def boundary7 : Packed := (70, 0x3e6400000000000000000, 0x79ab55555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000)
def boundary8 : Packed := (69, 0xfd50000000000000000000000000001555555555555555555555555555555555555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x1e55af5555)
def calibrationExit : Packed := (7, 0x1, 0x1eab55555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa800000000000000000000000000000002)

end PalomarI0469
