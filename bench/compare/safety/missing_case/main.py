def area(s):
    match s:
        case ("square", a):
            return a * a
        case ("rect", w, h):
            return w * h


print(area(("triangle", 4, 6)))
