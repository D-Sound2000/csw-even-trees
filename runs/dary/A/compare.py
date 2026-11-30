def solve(data):
    lhs=data['literal']
    rhs=data['recurrence']
    expected=[]
    for item in rhs['scores']:
        for pair in item[2]:
            expected.append([item[0],pair[0],pair[1]])
    ok=lhs['maxima']==sorted(expected)
    return {'matches':ok,'split_target_cells':len(expected),'d':lhs['d'],'n':lhs['n'],'host_shapes':lhs['host_shapes'],'masks':lhs['masks'],'host_target_cells':lhs['host_target_cells']}
