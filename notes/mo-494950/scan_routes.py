"""Enumerate corner-to-corner scan routes that cross the common rim of successive faces."""

def find_route(odd):
    """Choose a scan axis and an outgoing rim for each face, minimizing hinge steps."""
    best = None
    def walk(face, corner, incoming, visited, steps, cost):
        nonlocal best
        side = (face, corner[face])
        if side in visited or (best is not None and cost >= best[0]):
            return
        tangent = [axis for axis in range(3) if axis != face]
        for span in tangent:
            end = tuple(v ^ (axis == span or (odd and axis != face))
                        for axis, v in enumerate(corner))
            for out in tangent:
                added = int(incoming is not None and incoming != span) + int(out != span)
                row = (face, corner, span, out)
                path = steps + [row]
                total = cost + added
                if len(path) == 6:
                    if best is None or total < best[0]:
                        best = total, path
                    continue
                walk(3-face-out, end, out, visited | {side}, path, total)
    walk(0, (0, 0, 0), None, set(), [], 0)
    return best

if __name__ == "__main__":
    for odd in (False, True):
        print(odd, find_route(odd))

